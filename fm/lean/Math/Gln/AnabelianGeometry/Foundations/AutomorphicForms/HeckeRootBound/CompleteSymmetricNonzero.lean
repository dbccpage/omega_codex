import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Correspondence
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
variable {Om : Type} [Field Om]

def eB (B : Multiset Om) : Om⟦X⟧ := (B.map fun b => 1 - C b * X).prod
def pB (B : Multiset Om) : Om⟦X⟧ := mk fun n => if n = 0 then 0 else psm B n

theorem geo (b : Om) : (1 - C b * X : Om⟦X⟧) * mk (fun n => b ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · simp [sub_mul, mul_assoc, coeff_succ_X_mul, pow_succ', coeff_one]

theorem X_mul_derivative_eB (B : Multiset Om) : X * CompatibilityTheory.PowerSeries.derivative Om (eB B) = -(eB B * pB B) := by
  induction B using Multiset.induction_on with
  | empty =>
    have : pB (0 : Multiset Om) = 0 := by ext n; simp [pB, psm]
    simp [eB, this]
  | cons b B ih =>
    have e1 : eB (b ::ₘ B) = (1 - C b * X) * eB B := by simp [eB]
    have e2 : pB (b ::ₘ B) = mk (fun n => b ^ n) - 1 + pB B := by
      ext n; rcases n with _ | n <;> simp [pB, psm, coeff_one]
    have e3 : CompatibilityTheory.PowerSeries.derivative Om (1 - C b * X : Om⟦X⟧) = -C b := by simp [Derivation.leibniz]
    rw [e1, e2, Derivation.leibniz, e3]
    simp only [smul_eq_mul]
    linear_combination (1 - C b * X) * ih + eB B * geo b

theorem constantCoeff_eB (B : Multiset Om) : constantCoeff (eB B) = 1 := by
  simp [eB, map_multiset_prod]

theorem powerSeries_eq_zero_of_X_mul_derivative_eq [CharZero Om] (G S : Om⟦X⟧) (hS : constantCoeff S = 0) (h0 : constantCoeff G = 0) (h : X * CompatibilityTheory.PowerSeries.derivative Om G = G * S) : G = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    have := congrArg (coeff (n + 1)) h
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mul, Finset.sum_eq_zero] at this
    · exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
    · rintro ⟨i, j⟩ hij
      have : i + j = n + 1 := by simpa using hij
      rcases j with _ | j
      · simp [hS]
      · rw [ih i (by omega)]; simp

theorem mul_eB_eq_eB_of_X_mul_derivative_eq [CharZero Om] (L : Om⟦X⟧) (B B' : Multiset Om) (h0 : constantCoeff L = 1) (h : X * CompatibilityTheory.PowerSeries.derivative Om L = L * (pB B' - pB B)) : L * eB B' = eB B := by
  rw [← sub_eq_zero]
  refine powerSeries_eq_zero_of_X_mul_derivative_eq _ (-pB B) (by rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, pB, coeff_mk]; simp) (by simp [constantCoeff_eB, h0]) ?_
  rw [map_sub, Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination L * X_mul_derivative_eB B' + eB B' * h - X_mul_derivative_eB B

theorem eB_eq_prod_one_sub_mul_X (B : Multiset Om) : eB B = ((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map, eB]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp, map_sub, map_mul, map_one]
  simp

theorem coeff_poly (P : Polynomial Om) (L : Om⟦X⟧) (n : ℕ) (hn : P.natDegree ≤ n) :
    coeff n ((P : Om⟦X⟧) * L) = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * coeff (n - i) L := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]

theorem pole (L : Om⟦X⟧) (B B' : Multiset Om) (q : Om) (hq : q ≠ 0) (h1 : q ∈ B') (h2 : q ∉ B) (h : L * eB B' = eB B) :
    ∃ (Q : ℕ → Om) (r n₁ : ℕ) (c : Om), c ≠ 0 ∧ ∀ n, n₁ ≤ n → ∑ i ∈ Finset.range (r + 1), Q i * (coeff (n - i) L / q ^ (n - i)) = c := by
  obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem h1
  have e1 : eB (q ::ₘ B') = (1 - C q * X) * eB B' := by simp [eB]
  have e2 : eB B' * L = eB B * mk (fun n => q ^ n) := by
    rw [← h, e1]; linear_combination (-(L * eB B')) * geo q
  rw [eB_eq_prod_one_sub_mul_X, eB_eq_prod_one_sub_mul_X] at e2
  have e3 : ((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om).eval q⁻¹ ≠ 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at e
    have : q = b := by field_simp at e; linear_combination e
    exact h2 (this ▸ hb)
  generalize ((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) = P at e2 e3
  generalize ((B'.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) = E at e2
  refine ⟨fun i => E.coeff i / q ^ i, E.natDegree, E.natDegree + P.natDegree, _, e3, fun n hn => ?_⟩
  have := congrArg (coeff n) e2
  rw [coeff_poly _ _ _ (by omega), coeff_poly _ _ _ (by omega)] at this
  apply mul_left_cancel₀ (pow_ne_zero n hq)
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (this.trans (Finset.sum_congr rfl fun i hi => ?_))
  · have := Finset.mem_range.1 hi
    rw [pow_sub₀ _ hq (by omega)]; field_simp
  · have := Finset.mem_range.1 hi
    rw [coeff_mk, pow_sub₀ _ hq (by omega), inv_pow]; ring

theorem hC_ne (A : Multiset Om) (h0 : 0 ∉ A) (hA : A ≠ 0) : ∃ n, 1 ≤ n ∧ FunctionFieldLFunctionRoots.hC A n ≠ 0 := by
  by_contra hn
  push Not at hn
  have e : (A.map fun a => (mk fun n => a ^ n : Om⟦X⟧)).prod = 1 := by
    ext n
    rcases n with _ | n
    · have : ∀ a : Om, constantCoeff (mk fun n => a ^ n) = 1 := fun a => by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
      simp [map_multiset_prod, this]
    · rw [coeff_one, if_neg (by omega)]; exact hn _ (by omega)
  have e2 : eB A * (A.map fun a => (mk fun n => a ^ n : Om⟦X⟧)).prod = 1 := by
    rw [eB, ← Multiset.prod_map_mul]; simp [geo]
  rw [e, mul_one, eB_eq_prod_one_sub_mul_X, ← Polynomial.coe_one, Polynomial.coe_inj] at e2
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
  have := congrArg (Polynomial.eval a⁻¹) e2
  have h1 : a ≠ 0 := fun e => h0 (e ▸ ha)
  simp [h1] at this
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
