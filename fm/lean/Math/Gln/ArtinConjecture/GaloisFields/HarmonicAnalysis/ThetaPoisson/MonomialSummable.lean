import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MonomialSummand
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.HermitianLowerBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

lemma herm_rsmul (H : J → J → ℂ) (r : ℝ) (l : J → ℂ) :
    ArtinSoluble.Z.K.herm (Matrix.of (r • H)) l l = (r : ℂ) * ArtinSoluble.Z.K.herm (Matrix.of H) l l := by
  simp only [ArtinSoluble.Z.K.herm, dotProduct, mulVec, of_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma norm_mo_le_norm_pow (d : J →₀ ℕ) (v : J → ℂ) : ‖mo d v‖ ≤ ‖v‖ ^ (∑ j ∈ d.support, d j) := by
  rw [mo, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) _

lemma norm_gaussianMonomial_le (d : J →₀ ℕ) (H : J → J → ℂ) (r c : ℝ) (r0 : 0 ≤ r)
    (hc : ∀ l : J → ℂ, c * ‖l‖ ^ 2 ≤ (ArtinSoluble.Z.K.herm (Matrix.of H) l l).re) (l : J → ℂ) :
    ‖ga d H r l‖ ≤ ‖l‖ ^ (∑ j ∈ d.support, d j) * Real.exp (-(r * c * ‖l‖ ^ 2)) := by
  rw [ga, norm_mul, Complex.norm_exp]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · simpa [norm_star] using norm_mo_le_norm_pow d (star l)
  · rw [herm_rsmul, neg_re, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (hc l) r0
    linarith

lemma gauss_pow (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (D k : ℕ) :
    t ^ D * Real.exp (-(a * t ^ 2)) ≤ (k ! / a ^ k) * t ^ ((D : ℤ) - 2 * k) := by
  have e := Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) k
  have hs : 0 < (a * t ^ 2) ^ k / k ! := by positivity
  have h1 := inv_anti₀ hs e
  rw [Real.exp_neg, zpow_sub₀ ht.ne', zpow_natCast, show (2 * k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  calc t ^ D * (Real.exp (a * t ^ 2))⁻¹ ≤ t ^ D * ((a * t ^ 2) ^ k / k !)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (k ! / a ^ k) * (t ^ D / t ^ (2 * k)) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 k]
        field_simp

theorem monoSum : MonoSum := by
  intro J _ _ _ Λ _ _ x d H hH r r0
  obtain ⟨c, c0, hc⟩ := herm_lower {H} (by simpa using hH) isCompact_singleton
  set D := ∑ j ∈ d.support, d j
  set k := D + Module.finrank ℤ Λ + 1
  set n : ℤ := (D : ℤ) - 2 * k
  have hn : n < -(Module.finrank ℤ Λ : ℤ) := by simp only [n, k]; push_cast; omega
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_sub_zpow Λ n hn (-x)).mul_left (k ! / (r * c) ^ k)) ?_
  rw [Filter.eventually_cofinite]
  refine ((Set.finite_singleton (-x)).preimage Subtype.val_injective.injOn).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_contra hne
  have t0 : 0 < ‖x + (z : J → ℂ)‖ := norm_pos_iff.2 fun h => hne (by rw [← neg_eq_of_add_eq_zero_right h])
  have := (norm_gaussianMonomial_le d H r c r0.le (hc H rfl) (x + z)).trans
    (by simpa [mul_assoc] using gauss_pow (r * c) _ (mul_pos r0 c0) t0 D k)
  rw [show (z : J → ℂ) - -x = x + z by abel] at hz
  linarith
end ArtinGaloisProofs.ThetaPoissonAsymptotics
