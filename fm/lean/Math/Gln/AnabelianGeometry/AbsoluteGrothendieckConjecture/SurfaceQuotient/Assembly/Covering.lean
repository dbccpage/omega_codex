import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_idx {F : Type} [Group F] [TopologicalSpace F] {U U' : Subgroup F} (h : IsIndexPKernel p U U') :
    U'.index = p * U.index := by
  obtain ⟨hle, ch, -, hs, hk⟩ := h
  have e : U'.subgroupOf U = ch.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact hk x
  have h1 : U'.relIndex U = p := by
    rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    simp
  rw [← Subgroup.relIndex_mul_index hle, h1]

theorem as_cov : OpenSubgroupFormUnitIndex p := by
  intro G _ _ _ _ _ _ g a b W g' a' b' hP hS hW hS'
  have key : ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ (g1 : ℕ) (a1 b1 : Fin g1 → V), SurfSys p V g1 a1 b1 ∧
      ∀ l l' : G → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → om p a1 b1 l l' = (V.index : ℤ_[p]) * om p a b l l' := by
    refine IndexPInduction.openSubgroupIndexPInduction_holds (p := p) G hP _ ⟨g, a, b, hS, fun l l' _ _ => by simp⟩ ?_
    rintro U U' hU ⟨g1, a1, b1, hS1, hom⟩ hI
    obtain ⟨g2, a2, b2, hS2, hom2⟩ := Final.surfaceIndexPStep_holds p G U U' g1 a1 b1 hU hI hS1
    refine ⟨g2, a2, b2, hS2, fun l l' hl hl' => ?_⟩
    rw [hom2 l l' (H2.h2_hom_restrict p hl) (H2.h2_hom_restrict p hl'), hom l l' hl hl', as_idx p hI]
    push_cast
    ring
  obtain ⟨g1, a1, b1, hS1, hom⟩ := key W hW
  obtain ⟨y, hy⟩ := H2.surfaceForm_proportional p G W g1 g' a1 b1 a' b' hS1 hS'.2.1
  obtain ⟨y', hy'⟩ := H2.surfaceForm_proportional p G W g' g1 a' b' a1 b1 hS' hS1.2.1
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := H2.h2_dual_pair p hS1
  have hu : y * y' = 1 := by
    have e1 := hy l0 m0 hl0 hm0
    have e2 := hy' l0 m0 hl0 hm0
    rw [h1] at e1 e2
    rw [e1] at e2
    linear_combination -e2
  refine ⟨Units.mkOfMulEqOne y y' hu, fun l l' hl hl' => ?_⟩
  rw [hy l l' (H2.h2_hom_restrict p hl) (H2.h2_hom_restrict p hl'), hom l l' hl hl', Units.val_mkOfMulEqOne]
  ring

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
