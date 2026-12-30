import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.AlgebraicClosedness.Basic

namespace AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
noncomputable section
open Polynomial

def absOf {L K : Type} [Field L] [NormedField K] (a : L →+* K) : AbsoluteValue L ℝ where
  toFun z := ‖a z‖
  map_mul' x y := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (a x) (a y)

theorem norm_eq_one_of_trivial {F : Type} [NormedField F] (L : Type) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] {K : Type} [NormedField K] [IsUltrametricDist K] (a : L →+* K)
    (ha : ∀ x : F, ‖a (algebraMap F L x)‖ = ‖x‖) (hF : ∀ x : F, ‖x‖ ≤ 1) (z : L) (hz : z ≠ 0) :
    ‖a z‖ = 1 := by
  have key : ∀ w : L, ‖a w‖ ≤ 1 := by
    intro w
    have hi : IsIntegral F w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
    apply root_le_one (a.comp (algebraMap F L)) (minpoly F w) (minpoly.monic hi)
    · intro n
      rw [RingHom.comp_apply, ha]
      exact hF _
    · rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have h1 := key z
  have h2 := key z⁻¹
  rw [map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖a z‖ := by
    rw [norm_pos_iff]
    exact (map_ne_zero a).mpr hz
  have : 1 ≤ ‖a z‖ := by
    rw [inv_le_one₀ hpos] at h2
    exact h2
  linarith

theorem uniqueness_holds₂ : Uniqueness₂ := by
  intro F _ _ _ L _ _ _ K₁ K₂ _ _ _ _ a b ha hb z
  by_cases hF : ∃ x : F, 1 < ‖x‖
  · let _ : NontriviallyNormedField F := { ‹NormedField F› with non_trivial := hF }
    have e1 := spectralNorm_unique_field_norm_ext (K := F) (L := L) (f := absOf a) ha z
    have e2 := spectralNorm_unique_field_norm_ext (K := F) (L := L) (f := absOf b) hb z
    exact e1.trans e2.symm
  · push Not at hF
    by_cases hz : z = 0
    · simp [hz]
    · rw [norm_eq_one_of_trivial L a ha hF z hz, norm_eq_one_of_trivial L b hb hF z hz]

end
end AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
