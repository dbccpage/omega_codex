import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Defs
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators MvPolynomial
noncomputable section
variable {G K : Type} [Group G] [Field K] [CharZero K] {g : ℕ}

def fieldBinomial : ℕ → K → K
  | 0, _ => 1
  | n + 1, x => fieldBinomial n x * (x - n) / (n + 1)

theorem fieldBinomial_succ_succ (n : ℕ) (x : K) : fieldBinomial (n + 1) (x + 1) = fieldBinomial n x * (x + 1) / (n + 1) := by
  induction n with
  | zero => simp [fieldBinomial]
  | succ n ih =>
    have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [fieldBinomial, ih, fieldBinomial]
    push_cast
    field_simp
    ring

theorem binomialFunction_pascal (n : ℕ) (x : K) : fieldBinomial (n + 1) (x + 1) - fieldBinomial (n + 1) x = fieldBinomial n x := by
  have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [fieldBinomial_succ_succ, fieldBinomial]
  field_simp
  ring

def binomialProduct₂ (x : Fin g × Bool → G → K) (a : Fin g × Bool →₀ ℕ) : G → K := fun w => ∏ r, fieldBinomial (a r) (x r w)

omit [Group G] [CharZero K] in
theorem binomialProduct_mem (x : Fin g × Bool → G → K) (U : Subalgebra K (G → K)) (h : ∀ r, x r ∈ U) (a : Fin g × Bool →₀ ℕ) :
    binomialProduct₂ x a ∈ U := by
  have h1 : ∀ r n, (fun w => fieldBinomial n (x r w)) ∈ U := by
    intro r n
    induction n with
    | zero => exact U.one_mem
    | succ n ih =>
      convert U.smul_mem (U.mul_mem ih (U.sub_mem (h r) (U.smul_mem U.one_mem (n : K)))) ((n : K) + 1)⁻¹ using 1
      funext w
      simp [fieldBinomial, div_eq_inv_mul]
  convert U.prod_mem (t := Finset.univ) fun r _ => h1 r (a r) using 1
  funext w
  simp [binomialProduct₂]

omit [Group G] [CharZero K] in
theorem binomialProduct_zero (x : Fin g × Bool → G → K) : binomialProduct₂ x 0 = 1 := by
  funext w; simp [binomialProduct₂, fieldBinomial]

omit [Group G] in
theorem mul_binomialProduct (x : Fin g × Bool → G → K) (a : Fin g × Bool →₀ ℕ) (u : Fin g × Bool) :
    x u * binomialProduct₂ x a = ((a u : K) + 1) • binomialProduct₂ x (a + Finsupp.single u 1) + (a u : K) • binomialProduct₂ x a := by
  funext w
  have h1 : (a u : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, binomialProduct₂]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    Finset.prod_congr rfl fun t ht => show fieldBinomial ((a + Finsupp.single u 1 : _ →₀ ℕ) t) (x t w) = fieldBinomial (a t) (x t w) by
      simp [Finset.ne_of_mem_erase ht]]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, fieldBinomial]
  field_simp
  ring

theorem B_D (b : Fin g × Bool → G) (x : Fin g × Bool → G → K) (h1 : ∀ r u v, x r (u * v) = x r u + x r v)
    (h2 : ∀ r s, x r (b s) = if r = s then 1 else 0) (a : Fin g × Bool →₀ ℕ) (u : Fin g × Bool) :
    generatorDifference b u (binomialProduct₂ x a) = if u ∈ a.support then binomialProduct₂ x (a - Finsupp.single u 1) else 0 := by
  funext w
  have e : generatorDifference b u (binomialProduct₂ x a) w = (fieldBinomial (a u) (x u w + 1) - fieldBinomial (a u) (x u w)) *
      ∏ t ∈ Finset.univ.erase u, fieldBinomial (a t) (x t w) := by
    show binomialProduct₂ x a (w * b u) - binomialProduct₂ x a w = _
    simp only [binomialProduct₂, h1, h2]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      Finset.prod_congr rfl fun t ht => show fieldBinomial (a t) (x t w + if t = u then 1 else 0) = fieldBinomial (a t) (x t w) by
        simp [Finset.ne_of_mem_erase ht], if_pos rfl]
    ring
  rw [e]
  split_ifs with h
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 h)
    simp only [binomialProduct₂]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      Finset.prod_congr rfl fun t ht => show fieldBinomial ((a - Finsupp.single u 1 : _ →₀ ℕ) t) (x t w) = fieldBinomial (a t) (x t w) by
        simp [Finset.ne_of_mem_erase ht], hn, binomialFunction_pascal]
    simp [hn]
  · rw [Finsupp.notMem_support_iff.1 h]
    simp [fieldBinomial]

def functionalSeriesPart (x : Fin g × Bool → G → K) (n : ℕ) : ((G → K) →ₗ[K] K) →ₗ[K] MvPolynomial (Fin g × Bool) K :=
  ∑ a ∈ Finset.finsuppAntidiag Finset.univ n, (monomial a).comp (LinearMap.applyₗ (binomialProduct₂ x a))

omit [Group G] [CharZero K] in
theorem coeff_functionalSeriesPart (x : Fin g × Bool → G → K) (n : ℕ) (ν : (G → K) →ₗ[K] K) (a : Fin g × Bool →₀ ℕ) :
    coeff a (functionalSeriesPart x n ν) = if a.degree = n then ν (binomialProduct₂ x a) else 0 := by
  simp [functionalSeriesPart, coeff_sum, coeff_monomial, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

omit [Group G] [CharZero K] in
theorem H_hom (x : Fin g × Bool → G → K) (n : ℕ) (ν : (G → K) →ₗ[K] K) : (functionalSeriesPart x n ν).IsHomogeneous n := by
  intro d hd
  (first | (unfold MvPolynomial.coeff at *; (rw [coeff_functionalSeriesPart] at hd)) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_functionalSeriesPart] at hd)) | ((first | rewrite [coeff_functionalSeriesPart] at hd | (unfold MvPolynomial.coeff at hd; rewrite [coeff_functionalSeriesPart] at hd) | ((repeat rewrite [← MvPolynomial.coeff] at hd); rewrite [coeff_functionalSeriesPart] at hd) | (have hh_ := coeff_functionalSeriesPart; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hd); rewrite [hh_] at hd; clear hh_) | (have hh_ := @coeff_functionalSeriesPart; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hd); rewrite [hh_] at hd; clear hh_) | erw [coeff_functionalSeriesPart] at hd | simp only [coeff_functionalSeriesPart] at hd | skip); (try with_reducible rfl)))
  rw [Finsupp.degree_eq_weight_one] at hd
  by_contra h
  exact hd (if_neg h)

omit [Group G] [CharZero K] in
theorem functionalSeriesPart_eq_zero (x : Fin g × Bool → G → K) (n : ℕ) (ν : (G → K) →ₗ[K] K) (h : ∀ a, ν (binomialProduct₂ x a) = 0) :
    functionalSeriesPart x n ν = 0 := by
  ext a; rw [coeff_functionalSeriesPart, h, ite_self, coeff_zero]

theorem H_D (b : Fin g × Bool → G) (x : Fin g × Bool → G → K) (h1 : ∀ r u v, x r (u * v) = x r u + x r v)
    (h2 : ∀ r s, x r (b s) = if r = s then 1 else 0) (ν : (G → K) →ₗ[K] K) (u : Fin g × Bool) :
    functionalSeriesPart x 0 (ν ∘ₗ generatorDifference b u) = 0 ∧ ∀ n, functionalSeriesPart x (n + 1) (ν ∘ₗ generatorDifference b u) = X u * functionalSeriesPart x n ν := by
  refine ⟨?_, fun n => ?_⟩
  · ext a
    rw [coeff_functionalSeriesPart, LinearMap.comp_apply, B_D b x h1 h2, CompatibilityTheory.MvPolynomial.coeff_zero]
    split_ifs with e e2
    · rw [(Finsupp.degree_eq_zero_iff a).1 e] at e2
      simp at e2
    · exact map_zero _
    · rfl
  · ext a
    rw [coeff_functionalSeriesPart, LinearMap.comp_apply, B_D b x h1 h2, CompatibilityTheory.MvPolynomial.coeff_X_mul', coeff_functionalSeriesPart]
    by_cases e : u ∈ a.support
    · have e1 : a = (a - Finsupp.single u 1) + Finsupp.single u 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 e)))).symm
      have e2 : a.degree = (a - Finsupp.single u 1).degree + 1 := by
        conv_lhs => rw [e1, map_add, Finsupp.degree_single]
      simp only [e, if_true, e2, Nat.add_right_cancel_iff]
    · simp only [e, if_false, map_zero, ite_self]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
