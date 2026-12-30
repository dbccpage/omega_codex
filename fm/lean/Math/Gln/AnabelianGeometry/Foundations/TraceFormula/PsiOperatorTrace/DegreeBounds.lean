import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.VanishingPolynomial
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PsiOnPolynomials
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.TraceInBasis

noncomputable section

namespace PadicSections
namespace G
namespace VanishingPolynomialDegreeBounds

open Polynomial

theorem psi_ev {R : Type} [CommRing R] {Y : Finset R} {Q : ℕ} [NeZero Q]
    (D : PsiSemilinearData.Dat (StableImageTrace.A0 R Y) Q)
    (hsi : D.si (StableImageTrace.yA R Y) = StableImageTrace.yA R Y ^ Q)
    (hC : ∀ r : R, D.si (algebraMap R[X] (StableImageTrace.A0 R Y) (C r)) = algebraMap R[X] (StableImageTrace.A0 R Y) (C r))
    (hy : D.y = StableImageTrace.yA R Y)
    (hE : expand R Q (VanishingPolynomial.VanishingPolynomialWithZero R Y) = VanishingPolynomial.VanishingPolynomialWithZero R Y * VanishingPolynomial.G0 R Y Q)
    (b : StableImageTrace.A0 R Y) (K : R[X]) (N : ℕ)
    (hK : algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q) ^ N * b = algebraMap R[X] (StableImageTrace.A0 R Y) K)
    (j : ℕ) :
    PsiSemilinearData.psi D (b * (BasisTraceComputation.wi R Y ^ N * StableImageTrace.yA R Y ^ j)) =
      BasisTraceComputation.wi R Y ^ N * algebraMap R[X] (StableImageTrace.A0 R Y) (contract Q (K * X ^ j)) := by
  have hsE : D.si (algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y)) =
      algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y) * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q) := by
    rw [PsiOnPolynomials.si_algebraMap_eq_algebraMap_expand D hsi hC, hE, map_mul]
  have hw := BasisTraceComputation.inv_mul_algebraMap_vanishingPolynomial R Y
  have hsw : D.si (BasisTraceComputation.wi R Y) * (algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y) *
      algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q)) = 1 := by
    rw [← hsE, ← map_mul, hw, map_one]
  have h1 : D.si (BasisTraceComputation.wi R Y) * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q) = BasisTraceComputation.wi R Y := by
    linear_combination (-(D.si (BasisTraceComputation.wi R Y) * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q))) * hw +
      BasisTraceComputation.wi R Y * hsw
  have h2 : b * (BasisTraceComputation.wi R Y ^ N * StableImageTrace.yA R Y ^ j) =
      D.si (BasisTraceComputation.wi R Y ^ N) * algebraMap R[X] (StableImageTrace.A0 R Y) (K * X ^ j) := by
    calc b * (BasisTraceComputation.wi R Y ^ N * StableImageTrace.yA R Y ^ j)
        = b * ((D.si (BasisTraceComputation.wi R Y) * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q)) ^ N *
            StableImageTrace.yA R Y ^ j) := by rw [h1]
      _ = D.si (BasisTraceComputation.wi R Y) ^ N * ((algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y Q) ^ N * b) *
            StableImageTrace.yA R Y ^ j) := by ring
      _ = D.si (BasisTraceComputation.wi R Y ^ N) * algebraMap R[X] (StableImageTrace.A0 R Y) (K * X ^ j) := by
            rw [hK, map_pow, map_mul, map_pow]
  rw [h2, PsiOnPolynomials.psi_sigma_mul, PsiOnPolynomials.psi_poly D hsi hC hy]

theorem expand_ev {R : Type} [CommRing R] (Y : Finset R) (N : ℕ) (P : R[X])
    (hP : ∀ n, N * (Y.card + 2) + 1 ≤ n → P.coeff n = 0) :
    BasisTraceComputation.wi R Y ^ N * algebraMap R[X] (StableImageTrace.A0 R Y) P =
      ∑ i : Fin (N * (Y.card + 2) + 1), P.coeff i • BasisTraceComputation.ev R Y N i := by
  have hP' : P = ∑ i ∈ Finset.range (N * (Y.card + 2) + 1), C (P.coeff i) * X ^ i := by
    ext n
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hP n (by simpa using h)
  conv_lhs => rw [hP']
  rw [map_sum, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => BasisTraceComputation.wi R Y ^ N *
      algebraMap R[X] (StableImageTrace.A0 R Y) (C (P.coeff i) * X ^ i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BasisTraceComputation.smul_eq, BasisTraceComputation.ev, map_mul, map_pow]
  ring

theorem contract_coeff_zero {R : Type} [CommRing R] (Q : ℕ) (hQ : 0 < Q) (K : R[X]) (J j n : ℕ)
    (hK : K.natDegree < (Q - 1) * (J + 1)) (hj : j ≤ J) (hn : J + 1 ≤ n) :
    (contract Q (K * X ^ j)).coeff n = 0 := by
  rw [coeff_contract hQ.ne']
  apply coeff_eq_zero_of_natDegree_lt
  have h1 : (K * X ^ j).natDegree ≤ K.natDegree + j :=
    natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow_le j) _)
  have h2 : (Q - 1) * (J + 1) + (J + 1) = Q * (J + 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ]
  have h3 : Q * (J + 1) ≤ n * Q := by
    rw [mul_comm n]
    exact Nat.mul_le_mul_left Q hn
  linarith

theorem contract_diag {R : Type} [CommRing R] (Q : ℕ) (hQ : 0 < Q) (K : R[X]) (j : ℕ) :
    (contract Q (K * X ^ j)).coeff j = K.coeff ((Q - 1) * j) := by
  rw [coeff_contract hQ.ne']
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  have : j * (Q' + 1) = (Q' + 1 - 1) * j + j := by
    rw [Nat.add_sub_cancel]
    ring
  rw [this, coeff_mul_X_pow]

theorem sum_eval {R : Type} [CommRing R] (μ : Finset R) (q1 : ℕ) (hq1 : 0 < q1)
    (hpow : ∀ i : ℕ, ∑ z ∈ μ, z ^ i = if q1 ∣ i then (q1 : R) else 0) (K : R[X]) (J : ℕ)
    (hK : K.natDegree < q1 * (J + 1)) :
    (q1 : R) * ∑ j : Fin (J + 1), K.coeff (q1 * j) = ∑ z ∈ μ, K.eval z := by
  rw [Fin.sum_univ_eq_sum_range (fun j => K.coeff (q1 * j)) (J + 1),
    ← VanishingPolynomial.sum_dvd q1 (J + 1) hq1 K.coeff, Finset.mul_sum]
  simp_rw [eval_eq_sum_range' hK]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, hpow i]
  split_ifs <;> ring

theorem natDegree_vanishingPolynomial_le (R : Type) [CommRing R] (Y : Finset R) :
    (VanishingPolynomial.VanishingPolynomialWithZero R Y).natDegree ≤ Y.card + 1 := by
  unfold VanishingPolynomial.VanishingPolynomialWithZero
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_X_le (R := R)
  have h2 : (∏ a ∈ Y, (X - C a)).natDegree ≤ Y.card := by
    refine le_trans (natDegree_prod_le _ _) ?_
    have := Finset.sum_le_card_nsmul Y (fun a => (X - C a : R[X]).natDegree) 1
      (fun a _ => natDegree_X_sub_C_le a)
    simpa using this
  omega

theorem natDeg_G0 (R : Type) [CommRing R] (Y : Finset R) (Q : ℕ) :
    (VanishingPolynomial.G0 R Y Q).natDegree ≤ (Q - 1) * (Y.card + 1) := by
  unfold VanishingPolynomial.G0
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_X_pow_le (R := R) (Q - 1)
  have h2 : (∏ a ∈ Y, ∑ i ∈ Finset.range Q, (X : R[X]) ^ i * C a ^ (Q - 1 - i)).natDegree ≤
      Y.card * (Q - 1) := by
    refine le_trans (natDegree_prod_le _ _) ?_
    have := Finset.sum_le_card_nsmul Y
      (fun a => (∑ i ∈ Finset.range Q, (X : R[X]) ^ i * C a ^ (Q - 1 - i)).natDegree) (Q - 1)
      (fun a _ => by
        refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        rw [← C_pow]
        refine le_trans (natDegree_mul_C_le _ _) ((natDegree_X_pow_le i).trans ?_)
        have := Finset.mem_range.mp hi
        omega)
    simpa using this
  nlinarith

end VanishingPolynomialDegreeBounds
end G
end PadicSections
