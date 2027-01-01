import Target
import Thomassen.Lattice
import Thomassen.Drawing
import LeanPool.K5MinorFreeChoosability.Planar.Colouring
open LeanPool.K5MinorFreeChoosability
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro V _ G hp L hL
  obtain ⟨a,b,p,f,ab,ha,hb,inj,fi,avoid,apart,cover⟩ := DrawingBridge.drawing hp
  apply DrawingBridge.colour_all L hL
  intro he
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let : Nonempty V := ⟨a (Classical.choice he)⟩
  obtain ⟨l⟩ := OddGrid.makeLayout a b ab p f ha hb inj fi avoid apart
  exact exists_listColouring_of_isPlanar _ (SquareMesh.layout_planar G a b l cover)
    (fun v => L v.val) (fun v => (hL v.val).ge)
