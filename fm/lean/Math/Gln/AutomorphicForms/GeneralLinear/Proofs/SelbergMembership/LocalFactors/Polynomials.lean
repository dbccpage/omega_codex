import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.ReflectedOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership

theorem mono (A B : ℂ[X]) (hA : A ≠ 0) (hB : B ≠ 0) (h : ∀ x ≠ 0, A.roots.count x = B.roots.count x) :
    ∃ (C : ℂ) (j : ℤ), C ≠ 0 ∧ ∀ x : ℂ, x ≠ 0 → A.eval x = C * x ^ j * B.eval x := by
  set a := A.roots.count 0
  set b := B.roots.count 0
  have hA' : (X ^ b * A : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hA
  have hB' : (X ^ a * B : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hB
  have hr : (X ^ b * A : ℂ[X]).roots = (X ^ a * B : ℂ[X]).roots := by
    rw [roots_mul hA', roots_mul hB', roots_X_pow, roots_X_pow]
    ext x
    by_cases hx : x = 0
    · subst hx; simp [a, b, add_comm]
    · simp [Multiset.count_nsmul, hx, h x hx, Multiset.count_singleton]
  have e1 := (IsAlgClosed.splits (X ^ b * A : ℂ[X])).eq_prod_roots
  have e2 := (IsAlgClosed.splits (X ^ a * B : ℂ[X])).eq_prod_roots
  rw [hr] at e1
  have l1 := leadingCoeff_ne_zero.2 hA'
  have l2 := leadingCoeff_ne_zero.2 hB'
  set c1 := (X ^ b * A : ℂ[X]).leadingCoeff
  set c2 := (X ^ a * B : ℂ[X]).leadingCoeff
  set T := ((X ^ a * B : ℂ[X]).roots.map fun r => X - Polynomial.C r).prod
  refine ⟨c1 / c2, (a : ℤ) - b, div_ne_zero l1 l2, fun x hx => ?_⟩
  have f1 := congrArg (eval x) e1
  have f2 := congrArg (eval x) e2
  simp only [eval_mul, eval_pow, eval_X, eval_C] at f1 f2
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  have : x ^ b ≠ 0 := pow_ne_zero _ hx
  field_simp
  linear_combination c2 * f1 - c1 * f2

theorem eulerFactor_map_inv_eq_prod_mul_eval (γ : Multiset ℂ) (h : ∀ w ∈ γ, w ≠ 0) (x : ℂ) :
    eulerFactorPolynomial (γ.map (·⁻¹)) x = (γ.map fun w => -w⁻¹).prod * (γ.map fun r => X - Polynomial.C r).prod.eval x := by
  induction γ using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons w γ ih =>
    have hw := h w (by simp)
    have := ih fun z hz => h z (by simp [hz])
    simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C] at this ⊢
    rw [this]; field_simp; ring

theorem conj_eulerFactor_map_inv_mul_pow (γ : Multiset ℂ) (q : ℝ) (x : ℂ) (hx : x ≠ 0) :
    conj (eulerFactorPolynomial (γ.map (·⁻¹)) (conj (1 / (q * x)))) * x ^ γ.card = ((γ.map fun w : ℂ => conj (1 / (q * w))).map fun r => X - Polynomial.C r).prod.eval x := by
  induction γ using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons w γ ih =>
    simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, Multiset.card_cons, map_mul, pow_succ] at ih ⊢
    rw [← ih]
    generalize (starRingEnd ℂ) (Multiset.prod _) = T
    simp only [map_sub, map_one, map_mul, map_div₀, map_inv₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp

theorem core (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (q : ℝ) (hq : 0 < q)
    (h : ∀ x ≠ 0, Q.rootMultiplicity x + Q.rootMultiplicity (conj (1 / (q * x))) = P.rootMultiplicity x + P.rootMultiplicity (conj (1 / (q * x)))) :
    ∃ (β : Multiset ℂ) (C : ℂ) (j : ℤ), 0 ∉ β ∧ (∀ z ≠ 0, β.count z = Q.rootMultiplicity z⁻¹ - P.rootMultiplicity z⁻¹) ∧ C ≠ 0 ∧
      ∀ X : ℂ, X ≠ 0 → P.eval X * eulerFactorPolynomial β X = C * X ^ j * Q.eval X * conj (eulerFactorPolynomial β (conj (1 / (q * X)))) := by
  set γ := (Q.roots - P.roots).filter (· ≠ 0) with hγ
  have h0 : ∀ w ∈ γ, w ≠ 0 := fun w hw => (Multiset.mem_filter.1 hw).2
  have hc : ∀ w ≠ 0, γ.count w = Q.rootMultiplicity w - P.rootMultiplicity w := by
    intro w hw
    rw [hγ, Multiset.count_filter_of_pos (p := (· ≠ 0)) hw, Multiset.count_sub, count_roots, count_roots]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set ι : ℂ → ℂ := fun w => conj (1 / (q * w)) with hι
  have hii : ∀ w, ι (ι w) = w := by
    intro w
    simp only [hι, map_one, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    by_cases hw : w = 0
    · simp [hw]
    · field_simp
  have hinj : Function.Injective ι := Function.LeftInverse.injective hii
  have m1 : ∀ δ : Multiset ℂ, (δ.map fun r => X - Polynomial.C r).prod ≠ 0 := fun δ => (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r).ne_zero
  obtain ⟨C, j, hC, hE⟩ := mono (P * (γ.map fun r => X - Polynomial.C r).prod) (Q * ((γ.map ι).map fun r => X - Polynomial.C r).prod)
    (mul_ne_zero hP (m1 _)) (mul_ne_zero hQ (m1 _)) (by
      intro x hx
      have hx' : ι x ≠ 0 := by simp [hι, hx, hqc]
      rw [roots_mul (mul_ne_zero hP (m1 _)), roots_mul (mul_ne_zero hQ (m1 _)), roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C, Multiset.count_add, Multiset.count_add]
      have : (γ.map ι).count x = γ.count (ι x) := by
        conv_lhs => rw [← hii x]
        exact Multiset.count_map_eq_count' ι γ hinj _
      rw [this, hc x hx, hc _ hx', count_roots, count_roots]
      have := h x hx
      simp only [hι]
      omega)
  have hK : (γ.map fun w => -w⁻¹).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun hm => ?_
    obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 hm
    exact h0 w hw (by simpa using e)
  refine ⟨γ.map (·⁻¹), (γ.map fun w => -w⁻¹).prod * C, j + γ.card, ?_, fun z hz => ?_, mul_ne_zero hK hC, fun x hx => ?_⟩
  · intro hm
    obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 hm
    exact h0 w hw (by simpa using e)
  · rw [← hc _ (inv_ne_zero hz)]
    conv_lhs => rw [← inv_inv z]
    exact Multiset.count_map_eq_count' _ γ inv_injective _
  · have e := hE x hx
    rw [eval_mul, eval_mul, ← conj_eulerFactor_map_inv_mul_pow γ q x hx] at e
    rw [eulerFactor_map_inv_eq_prod_mul_eval γ h0 x, zpow_add₀ hx, zpow_natCast]
    linear_combination (γ.map fun w => -w⁻¹).prod * e

end GeneralLinearForms.Proofs₂.SelbergMembership_loc
