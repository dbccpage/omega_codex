import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.SquareSummability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
set_option autoImplicit false
open NumberField Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4b
open ArtinGalois.Pair

section ind
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_le' {b : Dat K} {X : ℝ} (hX : 0 ≤ X) (v : RamanujanSelberg.Pl F) (m : ℕ)
    (h : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.inertiaDeg (𝓞 F) ∣ m →
      ‖b w (m / w.asIdeal.inertiaDeg (𝓞 F))‖ ≤ X) :
    ‖ind F b v m‖ ≤ X * Module.finrank F K := by
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v,
    Nat.cast_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  have hw' : w.under (𝓞 F) = v := (Set.Finite.mem_toFinset (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)).1 hw
  split_ifs with hd
  · rw [norm_mul, Complex.norm_natCast, mul_comm X]
    refine mul_le_mul ?_ (h w hw' hd) (norm_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  · simp only [norm_zero]; positivity

theorem norm_formCoefficient_le_of_root_bound (f : RamanujanSelberg.Form K) (θ : ℝ)
    (hθ : ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat w f.φ a → ∀ z ∈ a, ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ θ)
    (w : RamanujanSelberg.Pl K) (j : ℕ) : ‖cuspFormDatum f w j‖ ≤ f.n * ((Ideal.absNorm w.asIdeal : ℝ) ^ θ) ^ j := by
  unfold cuspFormDatum ps sat
  split_ifs with h
  · refine (norm_ps_le _ _ _ (hθ w _ h.choose_spec)).trans ?_
    rw [h.choose_spec.1]
  · simp only [Multiset.map_zero, Multiset.sum_zero, norm_zero]; positivity

theorem absNorm_over (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (hw : w.under (𝓞 F) = v) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := w.asIdeal)).symm

theorem norm_induced_formCoefficient_le (f : RamanujanSelberg.Form K) (θ : ℝ)
    (hθ : ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat w f.φ a → ∀ z ∈ a, ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ θ)
    (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ‖ind F (cuspFormDatum f) v m‖ ≤ f.n * ((Ideal.absNorm v.asIdeal : ℝ) ^ θ) ^ m * Module.finrank F K := by
  refine ind_le' (by positivity) v m fun w hw hd => ?_
  refine (norm_formCoefficient_le_of_root_bound f θ hθ w _).trans (le_of_eq ?_)
  rw [absNorm_over v w hw, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg _), ← pow_mul,
    Nat.mul_div_cancel' hd]

end ind

end ArtinGaloisProofs.a4b
