import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.MatrixCoefficientLinearity

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open Function (support)
open Polynomial GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.PoleOrderIdentity
open scoped Classical ComplexConjugate

theorem exists_polynomial_eval_eq_laurent {t : ℤ → ℂ} (ht : (support t).Finite) :
    ∃ (N : ℕ) (P : ℂ[X]), (∀ X : ℂ, X ≠ 0 → P.eval X = X ^ N * ∑' e, X ^ e * t e) ∧ (P = 0 → t = 0) := by
  obtain ⟨m, hm⟩ := ht.bddBelow
  have hN : ∀ e ∈ ht.toFinset, 0 ≤ e + m.natAbs := fun e he => by
    have := hm (ht.mem_toFinset.1 he); omega
  refine ⟨m.natAbs, ∑ e ∈ ht.toFinset, monomial (e + m.natAbs).toNat (t e), fun X hX => ?_, fun h => funext fun e => ?_⟩
  · rw [tsum_eq_sum (s := ht.toFinset) (fun e he => by rw [show t e = 0 by simpa using he, mul_zero]), eval_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [eval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (hN e he), zpow_add₀ hX, zpow_natCast]; ring
  · by_contra h0
    have he : e ∈ ht.toFinset := ht.mem_toFinset.2 h0
    have := congrArg (coeff · (e + m.natAbs).toNat) h
    simp only [finset_sum_coeff, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single e, if_pos rfl] at this
    · exact h0 this
    · intro e' he' hne
      rw [if_neg]
      have := hN e he; have := hN e' he'; omega
    · exact fun h => absurd he h

theorem laurent_coeff_eq_zero_of_infinite {t : ℤ → ℂ} (ht : (support t).Finite) {S : Set ℂ} (hS : S.Infinite) (h : ∀ X ∈ S, X ≠ 0 ∧ ∑' e, X ^ e * t e = 0) : t = 0 := by
  obtain ⟨N, P, h1, h2⟩ := exists_polynomial_eval_eq_laurent ht
  refine h2 (eq_zero_of_infinite_isRoot _ (hS.mono fun X hX => ?_))
  show P.eval X = 0
  rw [h1 X (h X hX).1, (h X hX).2, mul_zero]

theorem summable_laurent_of_finite_support {t : ℤ → ℂ} (ht : (support t).Finite) (X : ℂ) : Summable fun e : ℤ => X ^ e * t e :=
  summable_of_hasFiniteSupport (ht.subset fun _ he => right_ne_zero_of_mul he)

theorem laurent_coeff_eq_of_infinite {t t' : ℤ → ℂ} (ht : (support t).Finite) (ht' : (support t').Finite) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ X ∈ S, X ≠ 0 ∧ ∑' e, X ^ e * t e = ∑' e, X ^ e * t' e) : t = t' := by
  refine sub_eq_zero.1 (laurent_coeff_eq_zero_of_infinite ((ht.union ht').subset (Function.support_sub t t')) hS fun X hX => ⟨(h X hX).1, ?_⟩)
  simp only [Pi.sub_apply, mul_sub]
  rw [(summable_laurent_of_finite_support ht X).tsum_sub (summable_laurent_of_finite_support ht' X), (h X hX).2, sub_self]

theorem eval_eulerPolynomial₃ (β : Multiset ℂ) (X : ℂ) : (eulerPolynomial₃ β).eval X = pol β X := by
  simp [eulerPolynomial₃, pol, eval_multiset_prod]

theorem ser_mul {t : ℤ → ℂ} {X Z : ℂ} (hX : X ≠ 0) (β : Multiset ℂ) (h : HasSum (fun e : ℤ => X ^ e * t e) Z) :
    HasSum (fun e : ℤ => X ^ e * ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * t (e - i)) (pol β X * Z) := by
  rw [← eval_eulerPolynomial₃, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPolynomial_le β)), Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine hasSum_sum fun i _ => ?_
  have := ((Equiv.subRight (i : ℤ)).hasSum_iff.2 h).mul_left ((eulerPolynomial₃ β).coeff i * X ^ i)
  convert this using 2 with e
  simp only [Function.comp_apply, Equiv.subRight_apply]
  rw [zpow_sub₀ hX, zpow_natCast]; field_simp

theorem coeff_conj (β : Multiset ℂ) (i : ℕ) : (eulerPolynomial₃ (β.map conj)).coeff i = conj ((eulerPolynomial₃ β).coeff i) := by
  rw [← coeff_map]
  congr 1
  simp [eulerPolynomial₃, Polynomial.map_multiset_prod]

theorem pol_conj (β : Multiset ℂ) (X : ℂ) : conj (pol β (conj X)) = pol (β.map conj) X := by
  simp [pol, map_multiset_prod]

theorem roots_eulerPolynomial₂ {β : Multiset ℂ} (h : 0 ∉ β) : (eulerPolynomial₃ β).roots = β.map (·⁻¹) := by
  induction β using Multiset.induction with
  | empty => simp [eulerPolynomial₃]
  | cons a A ih =>
    have ha : a ≠ 0 := fun e => h (by simp [e])
    have h2 : (1 - C a * X : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
      rw [mul_sub, ← C_mul]; simp [ha]; ring
    rw [eulerPolynomial_cons₂, roots_mul (by rw [← eulerPolynomial_cons₂]; exact eulerPolynomial_ne_zero₃ _), ih fun e => h (by simp [e]), h2, roots_C_mul _ (neg_ne_zero.2 ha), roots_X_sub_C]
    simp

theorem same_roots {A B : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0) (h : ∀ x ≠ 0, A.rootMultiplicity x = B.rootMultiplicity x) :
    ∃ (c : ℂ) (δ : ℤ), c ≠ 0 ∧ ∀ x ≠ 0, A.eval x = c * x ^ δ * B.eval x := by
  set a := A.rootMultiplicity 0
  set b := B.rootMultiplicity 0
  have hA' : A * X ^ b ≠ 0 := mul_ne_zero hA (pow_ne_zero _ X_ne_zero)
  have hB' : B * X ^ a ≠ 0 := mul_ne_zero hB (pow_ne_zero _ X_ne_zero)
  have e : (A * X ^ b).roots = (B * X ^ a).roots := by
    ext x
    rw [roots_mul hA', roots_mul hB', roots_X_pow, roots_X_pow, Multiset.count_add, Multiset.count_add, count_roots, count_roots]
    by_cases hx : x = 0
    · subst hx; simp [a, b, add_comm]
    · rw [h x hx]; simp [hx]
  have e1 := (IsAlgClosed.splits (A * X ^ b)).eq_prod_roots
  have e2 := (IsAlgClosed.splits (B * X ^ a)).eq_prod_roots
  rw [e] at e1
  have l1 := leadingCoeff_ne_zero.2 hA'
  have l2 := leadingCoeff_ne_zero.2 hB'
  refine ⟨(A * X ^ b).leadingCoeff / (B * X ^ a).leadingCoeff, a - b, div_ne_zero l1 l2, fun x hx => ?_⟩
  have f1 := congrArg (eval x) e1
  have f2 := congrArg (eval x) e2
  rw [eval_mul, eval_mul, eval_pow, eval_X, eval_C] at f1 f2
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  field_simp
  linear_combination (B * X ^ a).leadingCoeff * f1 - (A * X ^ b).leadingCoeff * f2

theorem shape_of {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {q : ℝ} (hq : 0 < q) {β : Multiset ℂ} (h0 : 0 ∉ β)
    (hβ : ∀ z ≠ 0, β.count z = ((Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹).toNat)
    (hs : ∀ x : ℂ, x ≠ 0 → Q.rootMultiplicity x + Q.rootMultiplicity (conj (1 / (q * x))) = P.rootMultiplicity x + P.rootMultiplicity (conj (1 / (q * x)))) :
    ∃ (c : ℂ) (δ : ℤ), c ≠ 0 ∧ ∀ x ≠ 0, P.eval x * pol β x = c * x ^ δ * pol (β.map conj) (q * x)⁻¹ * Q.eval x := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set D : ℂ[X] := ((β.map fun b : ℂ => conj b / q).map fun a => X - C a).prod with hD
  have hD0 : D ≠ 0 := (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  have hDe : ∀ x : ℂ, x ≠ 0 → D.eval x = x ^ β.card * pol (β.map conj) (q * x)⁻¹ := fun x hx => by
    rw [hD, pol, eval_multiset_prod, ← Multiset.prod_replicate, ← Multiset.map_const', Multiset.map_map, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]; field_simp
  obtain ⟨c, δ, hc, h⟩ := same_roots (mul_ne_zero hP (eulerPolynomial_ne_zero₃ β)) (mul_ne_zero hD0 hQ) fun x hx => by
    rw [rootMultiplicity_mul (mul_ne_zero hP (eulerPolynomial_ne_zero₃ β)), rootMultiplicity_mul (mul_ne_zero hD0 hQ), ← count_roots (eulerPolynomial₃ β), ← count_roots D,
      roots_eulerPolynomial₂ h0, hD, roots_multiset_prod_X_sub_C]
    have c1 := Multiset.count_map_eq_count' (·⁻¹) β inv_injective x⁻¹
    have c2 := Multiset.count_map_eq_count' (fun b : ℂ => conj b / q) β (fun a b h => by
      exact (starRingEnd ℂ).injective (by simpa [hqc] using h)) (conj (q * x))
    have e1 : conj (conj (q * x)) / q = x := by rw [Complex.conj_conj]; field_simp
    simp only [inv_inv, e1] at c1 c2
    have hz : conj (q * x) ≠ 0 := by simp [hx, hq.ne']
    have := hs x hx
    rw [one_div, map_inv₀] at this
    rw [c1, c2, hβ _ (inv_ne_zero hx), hβ _ hz, inv_inv]
    omega
  refine ⟨c, δ + β.card, hc, fun x hx => ?_⟩
  have := h x hx
  rw [eval_mul, eval_mul, eval_eulerPolynomial₃, hDe x hx] at this
  rw [this, zpow_add₀ hx, zpow_natCast]; ring

theorem const_of {t : ℤ → ℂ} (ht : (support t).Finite) {β b : Multiset ℂ} (hβ : 0 ∉ β) (hb : 0 ∉ b) (hc : β.card ≤ b.card) {c : ℂ} {S : Set ℂ}
    (hS : S.Infinite) (h : ∀ X ∈ S, X ≠ 0 ∧ pol b X * ∑' e, X ^ e * t e = c * pol β X) : ∀ e ≠ 0, t e = 0 := by
  obtain ⟨N, P, h1, h2⟩ := exists_polynomial_eval_eq_laurent ht
  have e : eulerPolynomial₃ b * P = C c * (X ^ N * eulerPolynomial₃ β) := by
    refine eq_of_infinite_eval_eq _ _ (hS.mono fun x hx => ?_)
    show eval x _ = eval x _
    simp only [eval_mul, eval_pow, eval_X, eval_C, eval_eulerPolynomial₃, h1 x (h x hx).1]
    linear_combination x ^ N * (h x hx).2
  by_cases hP : P = 0
  · intro e _; rw [h2 hP]; rfl
  have n1 := mul_ne_zero (eulerPolynomial_ne_zero₃ b) hP
  have n2 : X ^ N * eulerPolynomial₃ β ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (eulerPolynomial_ne_zero₃ β)
  have hc0 : c ≠ 0 := fun h0 => n1 (by rw [e, h0]; simp)
  have r := congrArg roots e
  rw [roots_mul n1, roots_C_mul _ hc0, roots_mul n2, roots_eulerPolynomial₂ hβ, roots_eulerPolynomial₂ hb, roots_X_pow] at r
  have le : b.map (·⁻¹) ≤ β.map (·⁻¹) := Multiset.le_iff_count.2 fun x => by
    by_cases hx : x = 0
    · rw [Multiset.count_eq_zero.2 (by simpa [hx] using hb)]; exact Nat.zero_le _
    · have := congrArg (Multiset.count x) r
      simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, if_neg hx] at this
      omega
  have eq : b = β := Multiset.map_injective inv_injective (Multiset.eq_of_le_of_card_le le (by simpa using hc))
  subst eq
  have e' : P = C c * X ^ N := mul_left_cancel₀ (eulerPolynomial_ne_zero₃ b) (by rw [e]; ring)
  have := laurent_coeff_eq_of_infinite ht (t' := Pi.single 0 c) ((Set.finite_singleton 0).subset Pi.support_single_subset) hS fun x hx => ⟨(h x hx).1, by
    have := h1 x (h x hx).1
    rw [e', eval_mul, eval_C, eval_pow, eval_X, mul_comm] at this
    rw [← mul_left_cancel₀ (pow_ne_zero _ (h x hx).1) this, tsum_eq_single 0 fun e he => by simp [he]]
    simp⟩
  intro e he
  rw [this]; simp [he]

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
