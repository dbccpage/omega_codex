import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base}

theorem primeNorm_cast_pos (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (0 : ℝ) < nm p := by
  have := (ArtinGaloisProofs.A6Mono.bar_facts hB p).2.2.2
  exact_mod_cast (by omega : 0 < nm p)

theorem primeNorm_cast_ne_zero (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (nm p : ℂ) ≠ 0 := by
  exact_mod_cast (primeNorm_cast_pos hB p).ne'

theorem mu_norm (p : B.P) : ‖(mu p : ℂ) / (Real.sqrt (deg p) : ℂ)‖ ≤ 1 := by
  have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (p.1.2.2).pos
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_one (by linarith)]
  unfold mu; split
  · simpa using hd
  · simp

theorem pairing_shift_shift_eq_add (hB : B.toPlaces.HasBoundedNormMultiplicity) (a b : B.P → ℂ) (u v : ℂ) : pr (sh a u) (sh b v) = pr (sh a (u + v)) b := by
  unfold pr sh
  refine tsum_congr fun p => ?_
  rw [(ArtinGaloisProofs.A6Mono.bar_facts hB p).2.1, neg_add, cpow_add _ _ (primeNorm_cast_ne_zero hB p)]
  ring

theorem sum_pairs {m : ℕ} (P : Fin m → Fin m → ℂ) (hP : ∀ i j, P i j = P j i) :
    (∑ i, ∑ j, P i j) / 2 = ∑ i, P i i / 2 + ∑ i, ∑ j, if i < j then P i j else 0 := by
  have e1 : ∀ i j, P i j = (if i < j then P i j else 0) + (if i = j then P i j else 0) + (if j < i then P i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have e2 : ∑ i, ∑ j, (if j < i then P i j else 0) = ∑ i, ∑ j, (if i < j then P i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hP]
  have e3 : ∑ i, ∑ j, P i j = ∑ i, ∑ j, (if i < j then P i j else 0) + ∑ i, P i i +
      ∑ i, ∑ j, (if j < i then P i j else 0) := by
    conv_lhs => enter [2, i, 2, j]; rw [e1 i j]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e3, e2, ← Finset.sum_div]
  ring

theorem asaiProduct_sum (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) {m : ℕ} (a : Fin m → B.P → ℂ) (K : ℝ)
    (hs : ∀ i, Summable fun p => ‖a i p‖) (hb : ∀ i p, ‖a i p‖ ≤ K) :
    Apm c (∑ i, a i) = (∏ i, Apm c (a i)) * ∏ i, ∏ j, if i < j then exp (pr (a i) (a j)) else 1 := by
  have sL : ∀ i, Summable fun p => mu p * a i p / (Real.sqrt (deg p) : ℂ) := by
    intro i
    refine Summable.of_norm_bounded (hs i) fun p => ?_
    rw [mul_div_right_comm, norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)) (by rw [one_mul])
  have sP : ∀ i j, Summable fun p => a i p * a j (bar p) := by
    intro i j
    refine Summable.of_norm_bounded ((hs i).mul_right K) fun p => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb j _) (norm_nonneg _)
  have hL : ∑' p, mu p * (∑ i, a i) p / (Real.sqrt (deg p) : ℂ) = ∑ i, ∑' p, mu p * a i p / (Real.sqrt (deg p) : ℂ) := by
    rw [← Summable.tsum_finsetSum fun i _ => sL i]
    refine tsum_congr fun p => ?_
    rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
  have hP : pr (∑ i, a i) (∑ i, a i) = ∑ i, ∑ j, pr (a i) (a j) := by
    unfold pr
    have : ∀ i, ∑' p, ∑ j, a i p * a j (bar p) = ∑ j, ∑' p, a i p * a j (bar p) := fun i =>
      Summable.tsum_finsetSum fun j _ => sP i j
    simp_rw [← this]
    rw [← Summable.tsum_finsetSum fun i _ => ?_]
    · refine tsum_congr fun p => ?_
      simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    ·
      have : (fun p => ∑ j, a i p * a j (bar p)) = fun p => ∑ j ∈ Finset.univ, a i p * a j (bar p) := rfl
      rw [this]
      exact summable_sum fun j _ => sP i j
  unfold Apm
  rw [hL, hP, sum_pairs _ (fun i j => ArtinGaloisProofs.A6Mono.pairing_comm₂ hB _ _)]
  rw [show ((c : ℤ) : ℂ) * ∑ i, ∑' p, mu p * a i p / (Real.sqrt (deg p) : ℂ) +
      (∑ i, pr (a i) (a i) / 2 + ∑ i, ∑ j, if i < j then pr (a i) (a j) else 0) =
      ∑ i, (((c : ℤ) : ℂ) * ∑' p, mu p * a i p / (Real.sqrt (deg p) : ℂ) + pr (a i) (a i) / 2) +
      ∑ i, ∑ j, (if i < j then pr (a i) (a j) else 0) by
    rw [Finset.mul_sum, Finset.sum_add_distrib]; ring]
  rw [Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> simp

end ArtinGaloisProofs.a12_s4
