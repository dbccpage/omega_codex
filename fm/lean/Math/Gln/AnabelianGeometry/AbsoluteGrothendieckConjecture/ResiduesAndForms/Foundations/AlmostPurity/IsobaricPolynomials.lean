import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial
open scoped NNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

def isoWt (p : ℕ) {idx : Type*} : idx × ℕ → ℕ := fun q => p ^ q.2

theorem iso_renameW (p : ℕ) {idx : Type*} (b : idx) (n : ℕ) :
    IsWeightedHomogeneous (isoWt p) (rename (fun i => (b, i)) (wittPolynomial p ℚ n)) (p ^ n) := by
  classical
  rw [wittPolynomial, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  rw [Finsupp.mapDomain_single, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [isoWt, smul_eq_mul]
  rw [← pow_add]
  congr 1
  have := Finset.mem_range.1 hi
  omega

theorem iso_rat (p : ℕ) [Fact p.Prime] {idx : Type*} (Φ : MvPolynomial idx ℚ)
    (hΦ : ∀ n, IsWeightedHomogeneous (isoWt p)
      (bind₁ (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n)) Φ) (p ^ n))
    (n : ℕ) : IsWeightedHomogeneous (isoWt p) (wittStructureRat p Φ n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | h n IH =>
    rw [wittStructureRat_rec]
    have h1 := ((hΦ n).sub (IsWeightedHomogeneous.sum (Finset.range n) _ (p ^ n) (fun i hi => by
      have hin : i < n := Finset.mem_range.1 hi
      have := ((IH i hin).pow (p ^ (n - i))).C_mul ((p : ℚ) ^ i)
      have e : p ^ (n - i) • p ^ i = p ^ n := by
        rw [smul_eq_mul, ← pow_add]; congr 1; omega
      rw [e] at this
      exact this)))
    have h2 := h1.C_mul (1 / (p : ℚ) ^ n)
    simpa using h2

theorem iso_int (p : ℕ) [Fact p.Prime] {idx : Type*} (Φ : MvPolynomial idx ℤ)
    (hΦ : ∀ n, IsWeightedHomogeneous (isoWt p)
      (bind₁ (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n))
        (map (Int.castRingHom ℚ) Φ)) (p ^ n))
    (n : ℕ) : IsWeightedHomogeneous (isoWt p) (wittStructureInt p Φ n) (p ^ n) := by
  intro d hd
  apply iso_rat p _ hΦ n
  rw [← map_wittStructureInt, coeff_map, Ne, eq_intCast, Int.cast_eq_zero]
  exact hd

theorem iso_add (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsWeightedHomogeneous (isoWt p) (WittVector.wittAdd p n) (p ^ n) := by
  apply iso_int
  intro m
  simp only [map_add, map_X, bind₁_X_right]
  exact (iso_renameW p 0 m).add (iso_renameW p 1 m)

theorem iso_neg (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsWeightedHomogeneous (isoWt p) (WittVector.wittNeg p n) (p ^ n) := by
  apply iso_int
  intro m
  simp only [map_neg, map_X, bind₁_X_right]
  exact (iso_renameW p 0 m).neg

theorem val_intCast_le_one {L : Type*} [Field L] (v : Valuation L ℝ≥0) (a : ℤ) :
    v (a : L) ≤ 1 := by
  have hn : ∀ k : ℕ, v (k : L) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.map_add_le ih (by simp))
  cases a with
  | ofNat k => simpa using hn k
  | negSucc k => rw [Int.cast_negSucc, Valuation.map_neg]; exact_mod_cast hn (k + 1)

theorem val_aeval_le {σ : Type*} {L : Type*} [Field L] (v : Valuation L ℝ≥0) (w : σ → ℕ)
    (P : MvPolynomial σ ℤ) (D : ℕ) (hP : IsWeightedHomogeneous w P D) (f : σ → L) (M : ℝ≥0)
    (hf : ∀ s ∈ P.vars, v (f s) ≤ M ^ w s) : v (aeval f P) ≤ M ^ D := by
  classical
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, CompatibilityTheory.MvPolynomial.eval₂_eq]
  apply v.map_sum_le
  intro d hd
  rw [map_mul]
  have hc : v ((algebraMap ℤ L) (coeff d P)) ≤ 1 := by
    simpa using val_intCast_le_one v (coeff d P)
  have hw : Finsupp.weight w d = D := hP (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd)
  have hprod : v (∏ i ∈ d.support, f i ^ d i) ≤ M ^ D := by
    rw [map_prod, ← hw, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod' 
    intro i hi
    rw [map_pow, smul_eq_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hf i ((mem_vars_iff_mem_support i).2 ⟨d, hd, hi⟩)) _
  calc v ((algebraMap ℤ L) (coeff d P)) * v (∏ i ∈ d.support, f i ^ d i)
      ≤ 1 * M ^ D := mul_le_mul' hc hprod
    _ = M ^ D := one_mul _

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
