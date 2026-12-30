import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part08

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix Finset
open scoped Classical
variable {k : Type} [Field k] {α β κ : k} {r s t : ℕ} {f g : PolynomialPowerSeries k⟦X⟧}
theorem polynomialPowerSeries_ext_cf (h : ∀ i n j, cf i n j f = cf i n j g) : f = g := by ext j n i; exact h i n j
theorem coeff_coeff_dw (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (dw f)).coeff n = derivative (R := k) ((coeff j f).coeff n) := by
  rw [dw, coeff_mk, Polynomial.coeff_sum, Polynomial.sum, sum_eq_single n (fun b _ o => Polynomial.coeff_monomial_of_ne _ o.symm) fun o => by simp [Polynomial.notMem_support_iff.1 o], Polynomial.coeff_monomial_same]
theorem coeff_coeff_smul (c : k) (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (c • f)).coeff n = c • (coeff j f).coeff n := Polynomial.coeff_smul c (coeff j f) n
def aw : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := ⟨⟨(X * dw ·), fun f g => by rw [← mul_add]; congr 1; ext1; ext1; simp [coeff_coeff_dw]⟩, fun c f => by
  refine (congrArg (X * ·) ?_).trans (mul_smul_comm ..); ext1; ext1; rw [coeff_coeff_dw, coeff_coeff_smul, coeff_coeff_smul, coeff_coeff_dw, Derivation.map_smul]; rfl⟩
theorem aw_eq_X_mul_dw (f : PolynomialPowerSeries k⟦X⟧) : aw f = X * dw f := rfl
theorem dw_leibniz (f g : PolynomialPowerSeries k⟦X⟧) : dw (f * g) = dw f * g + f * dw g := by
  ext1; ext1
  simp only [coeff_coeff_dw, coeff_mul, map_add, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_mul, map_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem aw_mul (f g : PolynomialPowerSeries k⟦X⟧) : aw (f * g) = aw f * g + f * aw g := by simp only [aw_eq_X_mul_dw, dw_leibniz]; ring
theorem cf_D0₂ (i n j) : cf i n j (D0 α β f) = (i * α + j * β) * cf i n j f + (n + 1) * cf i (n + 1) j f := by
  have : coeff i ((coeff j (C (Polynomial.C (C α * X)) * dw f)).coeff n) = i * α * cf i n j f := by
    rw [coeff_C_mul, Polynomial.coeff_C_mul, coeff_coeff_dw, mul_assoc, coeff_C_mul]
    cases i <;> simp [coeff_succ_X_mul, coeff_derivative, cf]; ring
  simp only [cf, D0, WeightedDerivative, map_add, Polynomial.coeff_add, coeff_mk, Polynomial.coeff_smul, Polynomial.coeff_derivative, smul_eq_mul] at this ⊢
  rw [this, ← map_natCast (C (R := k)) j, ← map_mul, coeff_C_mul, ← Nat.cast_succ, ← map_natCast (C (R := k)), coeff_mul_C]; push_cast; ring
theorem cf_aw (i n j) : cf i n (j + 1) (aw f) = (i + 1) * cf (i + 1) n j f ∧ cf i n 0 (aw f) = 0 := by
  refine ⟨?_, by simp [cf, aw]⟩
  change coeff i ((coeff (j + 1) (X * dw f)).coeff n) = _
  rw [coeff_succ_X_mul, coeff_coeff_dw, coeff_derivative, mul_comm, cf]
def cl (i n j : ℕ) : PolynomialPowerSeries k⟦X⟧ →ₗ[k] k := ⟨⟨cf i n j, fun _ _ => by simp [cf]⟩, fun _ _ => by simp [cf, coeff_coeff_smul]⟩
theorem cf_eq_cl (i n j) (f : PolynomialPowerSeries k⟦X⟧) : cf i n j f = cl i n j f := rfl
variable (α β) in
def a0 : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := ⟨⟨D0 α β, fun f g => polynomialPowerSeries_ext_cf fun i n j => by rw [cf_eq_cl _ _ _ (_ + _), map_add]; simp only [← cf_eq_cl, cf_D0₂]; simp only [cf_eq_cl, map_add]; ring⟩,
  fun c f => polynomialPowerSeries_ext_cf fun i n j => by rw [cf_eq_cl _ _ _ (_ • D0 _ _ _), map_smul]; simp only [← cf_eq_cl, cf_D0₂]; simp only [cf_eq_cl, map_smul, smul_eq_mul, RingHom.id_apply]; ring⟩
theorem a0_eq_D0 (f : PolynomialPowerSeries k⟦X⟧) : a0 α β f = D0 α β f := rfl
theorem Dv_mul₂ {A : Type} [CommRing A] (b : A) (f g : PolynomialPowerSeries A) : WeightedDerivative b (f * g) = WeightedDerivative b f * g + f * WeightedDerivative b g := by
  ext1 j
  simp only [WeightedDerivative, coeff_mk, map_add, coeff_mul, smul_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x m => ?_
  rw [← mem_antidiagonal.1 m, Polynomial.derivative_mul]
  simp only [Algebra.smul_def, Nat.cast_add, map_mul, map_add]; ring
theorem a0_mul₂ (f g : PolynomialPowerSeries k⟦X⟧) : a0 α β (f * g) = a0 α β f * g + f * a0 α β g := by
  simp only [a0_eq_D0, D0, Dv_mul₂, dw_leibniz]; ring
theorem a0_aw_comm (f : PolynomialPowerSeries k⟦X⟧) : a0 α β (aw f) = aw (a0 α β f) + (β - α) • aw f := polynomialPowerSeries_ext_cf fun i n j => by
  rw [cf_eq_cl _ _ _ (_ + _), map_add, map_smul]
  simp only [← cf_eq_cl, a0_eq_D0, smul_eq_mul]
  cases j <;> simp only [cf_D0₂, (cf_aw _ _ 0).2, (cf_aw ..).1] <;> push_cast <;> ring
variable {μ : Fin r → k} {ν : Fin s → k} {ω : Fin t → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {A : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧)} {p : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)}
theorem Tm_apply₂ (a b) : Tm α β κ μ ν p a b = a0 α β (p a b) + (μ a - ν b - κ) • p a b := rfl
theorem Tm_add_mul (κ' : k) (q : Matrix (Fin s) (Fin t) (PolynomialPowerSeries k⟦X⟧)) : Tm α β (κ + κ') μ ω (p * q) = Tm α β κ μ ν p * q + p * Tm α β κ' ν ω q := ext fun a b => by
  simp only [Tm_apply₂, mul_apply, Matrix.add_apply, map_sum, smul_sum, ← sum_add_distrib, a0_mul₂]
  exact sum_congr rfl fun _ _ => by simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
theorem Tm_eq_zero_of_isWeightZeroMatrix (h : IsWeightZeroMatrix α β μ ν p) : Tm α β 0 μ ν p = 0 := ext fun a b => polynomialPowerSeries_ext_cf fun i n j => by
  rw [Tm_apply₂, cf_eq_cl, cf_eq_cl, map_add, map_smul, Matrix.zero_apply, map_zero, ← cf_eq_cl, ← cf_eq_cl, a0_eq_D0, smul_eq_mul]
  rw [cf_D0₂, show cf i (n + 1) j (p a b) = 0 from by_contra fun o => by simpa using (h _ _ _ _ _ o).1]
  by_cases o : cf i n j (p a b) = 0
  · simp [o]
  · rw [← (h _ _ _ _ _ o).2]; ring
variable (α β μ ν B A p) in
def IntertwinesOperatorPairs : Prop := Tm α β 0 μ ν p = 0 ∧ p * A = B * p + p.map aw
theorem aw_mulVec (x : Fin s → PolynomialPowerSeries k⟦X⟧) : (fun a => aw ((p *ᵥ x) a)) = p.map aw *ᵥ x + p *ᵥ fun a => aw (x a) := funext fun a => by simp [mulVec, dotProduct, aw_mul, sum_add_distrib]
theorem IntertwinesOperatorPairs.th (h : Tm α β 0 μ ν p = 0) (x) : (fun a => D0 α β ((p *ᵥ x) a) + μ a • (p *ᵥ x) a) = p *ᵥ fun a => D0 α β (x a) + ν a • x a := funext fun a => by
  have := congrFun₂ (Tm_add_mul (α := α) (β := β) (κ := 0) (μ := μ) (ν := ν) (ω := 0) (p := p) 0 (replicateCol (Fin 1) x)) a 0
  rw [h, Matrix.zero_mul, zero_add] at this
  simpa [Tm_apply₂, mul_apply, mulVec, dotProduct, ← a0_eq_D0] using this
theorem IntertwinesOperatorPairs.de (h : IntertwinesOperatorPairs α β μ ν B A p) (j x) : de α β μ B j (p *ᵥ x) = p *ᵥ de α β ν A j x := by
  have s (B A) : Tm α β (β - α) μ ν (B * p) = Tm α β (β - α) μ μ B * p ∧ Tm α β (β - α) μ ν (p * A) = p * Tm α β (β - α) ν ν A :=
    ⟨by simpa [h.1] using Tm_add_mul (α := α) (β := β) (κ := β - α) (μ := μ) (ν := μ) (ω := ν) (p := B) 0 p, by simpa [h.1] using Tm_add_mul (α := α) (β := β) (κ := 0) (μ := μ) (ν := ν) (ω := ν) (p := p) (β - α) A⟩
  have e (j) : (Tm α β (β - α) μ μ)^[j + 1] B * p = p * (Tm α β (β - α) ν ν)^[j + 1] A := by
    induction j with
    | zero =>
      refine ((s B A).1.symm.trans ?_).trans (s B A).2
      rw [h.2]
      refine ext fun a b => ?_
      have := congrArg aw (congrFun₂ h.1 a b)
      simp only [Tm_apply₂, Matrix.add_apply, map_apply, map_add, map_smul, a0_aw_comm, Matrix.zero_apply, map_zero] at this ⊢
      linear_combination (norm := module) -this
    | succ j i => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := j + 1), ← (s _ A).1, i, (s B _).2]
  cases j with
  | zero =>
    change B *ᵥ _ + (fun a => aw _) = p *ᵥ (A *ᵥ x + fun a => aw _)
    rw [aw_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, h.2, add_mulVec, add_assoc]
  | succ j => simp only [P.de, j.succ_ne_zero, if_false, add_zero, mulVec_mulVec, e]
theorem IntertwinesOperatorPairs.wd (h : IntertwinesOperatorPairs α β μ ν B A p) (l : List ℕ) (x) : l.foldr (P.de α β μ B) (p *ᵥ x) = p *ᵥ l.foldr (P.de α β ν A) x := by
  induction l with
  | nil => rfl
  | cons j l i => rw [List.foldr_cons, i, h.de, List.foldr_cons]
theorem hasOrderAtLeast_mul_left {n} (h : HasOrderAtLeast n g) (f) : HasOrderAtLeast n (f * g) := fun i m j l => by
  simp only [cf, coeff_mul, Polynomial.finset_sum_coeff, Polynomial.coeff_mul, map_sum]
  refine sum_eq_zero fun x a => sum_eq_zero fun y _ => sum_eq_zero fun z c => mul_eq_zero_of_right _ (h _ _ _ ?_)
  have := mem_antidiagonal.1 a; have := mem_antidiagonal.1 c; omega
theorem or_mulVec {n} {x : Fin s → PolynomialPowerSeries k⟦X⟧} (h : ∀ a, HasOrderAtLeast n (x a)) (a) : HasOrderAtLeast n ((p *ᵥ x) a) := fun i m j l => by
  rw [mulVec, dotProduct, cf_eq_cl, map_sum]; exact sum_eq_zero fun b _ => hasOrderAtLeast_mul_left (h b) _ i m j l
theorem hasOrderAtLeast_X_pow_mul {n N} : (HasOrderAtLeast (n + N) (X ^ N * f) → HasOrderAtLeast n f) ∧ HasOrderAtLeast N (X ^ N * f) :=
  ⟨fun h i m j l => by simpa [cf, coeff_X_pow_mul] using h i m (j + N) (by omega), fun i m j l => by rw [cf, coeff_X_pow_mul', if_neg (by omega)]; simp⟩
theorem hasOrderAtLeast_of_C_X_pow_mul {n N} (h : HasOrderAtLeast (n + N) (C (Polynomial.C (X ^ N)) * f)) : HasOrderAtLeast n f := fun i m j l => by simpa only [cf, coeff_C_mul, Polynomial.coeff_C_mul, coeff_X_pow_mul] using h (i + N) m j (by omega)
theorem hasOrderAtLeast_C_X_pow_mul {N} : HasOrderAtLeast N (C (Polynomial.C (X ^ N)) * f) := fun i m j l => by
  rw [cf, coeff_C_mul, Polynomial.coeff_C_mul, coeff_X_pow_mul', if_neg (by omega)]
end ProPGrothendieck.SO.P
