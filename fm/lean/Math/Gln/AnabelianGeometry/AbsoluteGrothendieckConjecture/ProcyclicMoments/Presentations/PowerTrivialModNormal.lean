import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Presentations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pres_o0 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (hPro : Pro p φ) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (hAb : HasAbelianisationCoordinates p V) : PowerNearlyFixesHoms p φ V := by
  obtain ⟨K, hK, hKo⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hV hAb 2
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hKo K.one_mem
  have hNV : ∀ y ∈ (N : Subgroup F), y ∈ NN p 2 V := fun y hy => by
    rw [← hK]; exact hN hy
  obtain ⟨j, hj⟩ := hPro (N : Subgroup F) N.isOpen' N.isNormal'
  refine ⟨j, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun lam hlam x hx => ?_⟩
  · have h1 := (hNV _ (hj x)).1
    have : x = (φ ^ p ^ j : MulAut F) x * (x⁻¹ * (φ ^ p ^ j : MulAut F) x)⁻¹ := by group
    rw [this]
    exact V.mul_mem hx (V.inv_mem h1)
  · have h1 := (hNV _ (hj x)).1
    have : (φ ^ p ^ j : MulAut F) x = x * (x⁻¹ * (φ ^ p ^ j : MulAut F) x) := by group
    rw [this]
    exact V.mul_mem hx h1
  · have hN2 := hNV _ (hj x)
    have hadd := hlam.2 x hx _ hN2.1
    rw [show x * (x⁻¹ * (φ ^ p ^ j : MulAut F) x) = (φ ^ p ^ j : MulAut F) x by group] at hadd
    rw [hadd, add_sub_cancel_left]
    exact hN2.2 lam hlam

theorem abelian_heisenberg_powerNearlyFixesHoms_of_presentation {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (φ : MulAut F) (hPro : Pro p φ)
    (hP : ∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) :
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ PowerNearlyFixesHoms p φ V := by
  intro V hV
  have h := presentationAbelianHeisenberg_holds p F hP V hV
  exact ⟨h.1, h.2, pres_o0 p φ hPro hV h.1⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
