import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open Polynomial ArtinAllFields ArtinAllFields.EisensteinLadder
variable {R R' : Type} [CommRing R] [CommRing R']

def newtonSer (a : ℕ → R) (N : ℕ) : PowerSeries R := .mk fun i => newton N a (i + 1)

theorem newton_pos (a : ℕ → R) (N k : ℕ) (h0 : a 0 = 1) :
    ∑ i ∈ Finset.range (k + 1), newton N a (i + 1) * a (k - i) = -(k + 1 : R) * a (k + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, h0, mul_one]
  conv_lhs => arg 2; rw [newton]
  rw [Finset.sum_range]
  have : ∀ i : Fin k, newton N a ((i : ℕ) + 1) * a (k - i) = a (k - i) * newton N a ((i : ℕ) + 1) := fun i => mul_comm _ _
  simp only [this]
  ring

theorem newton_id (a : ℕ → R) (N : ℕ) (h0 : a 0 = 1) :
    CompatibilityTheory.PowerSeries.derivative R (PowerSeries.mk a) + newtonSer a N * PowerSeries.mk a = 0 := by
  ext k
  rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  simp only [newtonSer, PowerSeries.coeff_mk, newton_pos a N k h0, map_zero]
  ring

theorem reverse_coe (W : R[X]) : (W.reverse : PowerSeries R) = .mk W.reverse.coeff := by
  ext k; simp

theorem psum_mul {W W' : R[X]} (h : W.Monic) (h' : W'.Monic) (j : ℕ) : psum j (W * W') = psum j W + psum j W' := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  unfold psum
  cases j with
  | zero => simp [newton, h.natDegree_mul h']
  | succ j =>
    have one {V : R[X]} (hV : V.Monic) : V.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hV.leadingCoeff]
    have i₁ := newton_id W.reverse.coeff W.natDegree (one h)
    have i₂ := newton_id W'.reverse.coeff W'.natDegree (one h')
    have i₃ := newton_id (W * W').reverse.coeff (W * W').natDegree (one (h.mul h'))
    rw [← reverse_coe] at i₁ i₂ i₃
    rw [reverse_mul (by rw [h.leadingCoeff, h'.leadingCoeff, one_mul]; exact one_ne_zero), Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at i₃
    have u : IsUnit ((W.reverse : PowerSeries R) * W'.reverse) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [Polynomial.constantCoeff_coe, one h, one h']
    have e : newtonSer (W * W').reverse.coeff (W * W').natDegree =
        newtonSer W.reverse.coeff W.natDegree + newtonSer W'.reverse.coeff W'.natDegree := by
      refine u.mul_right_cancel ?_
      rw [reverse_mul (by rw [h.leadingCoeff, h'.leadingCoeff, one_mul]; exact one_ne_zero)]
      linear_combination i₃ - (W'.reverse : PowerSeries R) * i₁ - (W.reverse : PowerSeries R) * i₂
    simpa [newtonSer] using congrArg (PowerSeries.coeff j) e

theorem map_newton' (f : R →+* R') (N : ℕ) (a : ℕ → R) (k : ℕ) : f (newton N a k) = newton N (fun i => f (a i)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton]
    | succ k =>
      rw [newton, newton]
      simp only [map_sub, map_neg, map_mul, map_add, map_natCast, map_one, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [ih _ (by omega)]

theorem psum_map [Nontrivial R'] (f : R →+* R') {W : R[X]} (h : W.Monic) (j : ℕ) : psum j (W.map f) = f (psum j W) := by
  unfold psum
  rw [map_newton', h.natDegree_map f]
  congr 1
  ext i
  rw [coeff_reverse, coeff_reverse, h.natDegree_map f, coeff_map]

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
