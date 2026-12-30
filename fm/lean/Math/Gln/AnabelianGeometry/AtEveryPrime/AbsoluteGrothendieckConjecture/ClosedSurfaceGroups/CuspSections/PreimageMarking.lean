import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem card_cusps_eq_index_mul_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) {g0 n0 : ℕ} {α0 β0 : Fin g0 → F} {x : Fin n0 → F}
    (hM0 : MarkSys p α0 β0 x) {W : Subgroup F} (hW : IsOpen (W : Set F)) (hR : Rad x ≤ W) {g n : ℕ}
    {α β : Fin g → W} {y : Fin n → W} (hM : MarkSys p α β y) (hC : CuspsOf x W y) : n = W.index * n0 := by
  obtain ⟨o, mal⟩ := CappedGroupWeights.cusps_malnormal_openSubgroup_atEveryPrime p hp hP W hW α β y hM
  obtain ⟨h1, -, h3⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp F g0 n0 α0 β0 x hP hM0
  have hinf : ∀ c t, Cyc (t * x c * t⁻¹) ⊓ W = Cyc (t * x c * t⁻¹) := fun c t =>
    inf_eq_left.2 ((cyc_le_of_isClosed (isClosed_rad₂ x) (conj_cusp_mem_rad x c t)).trans hR)
  rw [← Subgroup.relIndex_top_right]
  refine CappedGroupWeights.card_cusp_classes_eq_relIndex_mul x (fun e => (y e : F)) ?_ ?_ o (fun c => (h1 c).1) ?_ le_top
    (fun e e' s z _ => h3 e e' s z) (fun e e' s z hs hz h1 h2 => (mal e e' s z hs hz h1 h2).1)
  · intro e
    obtain ⟨c, t, ht⟩ := hC.1 e
    exact ⟨c, t, trivial, by rw [ht, hinf]⟩
  · intro c t _
    obtain ⟨e, u, hu, he⟩ := hC.2 c t
    exact ⟨e, u, hu, by rw [← he, hinf]⟩
  · intro e
    exact cyc_le_of_isClosed (W.isClosed_of_isOpen hW) (y e).2

end

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
