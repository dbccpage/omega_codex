import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem const_mem_polynomialSubring {c : ℂ} (hc : c ∈ IntegersAwayFrom₂ K 1) : (fun _ : Φ.T => c) ∈ Pol Φ K :=
  Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
theorem coordinate_mem_polynomialFunctions (i : Fin n) : yy Φ i ∈ Pol Φ K := Subring.subset_closure (Or.inr ⟨i, rfl⟩)
def ConstantFunctionB (Φ : Raw K₀ n g) : BaseFunction Φ := fun _ => (Φ.b : ℂ)
def BaseFunctionA (Φ : Raw K₀ n g) : BaseFunction Φ := fun τ => Φ.a τ
theorem constantFunctionB_mem_polynomialSubring : ConstantFunctionB Φ ∈ Pol Φ K := const_mem_polynomialSubring (natCast_mem _ _)
theorem generator_mem_regularSubring {f : BaseFunction Φ} (hf : f ∈ ({fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹} : Set (BaseFunction Φ))) :
    f ∈ RegK Φ K := Subring.subset_closure (Or.inr hf)
theorem mul_aeval_mem_polynomialSubring (p : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) (e : ℂ) (he : ∀ μ, e * (p.coeff μ : ℂ) ∈ IntegersAwayFrom₂ K 1) :
    (fun τ : Φ.T => e * MvPolynomial.aeval (Φ.y τ) p) ∈ Pol Φ K := by
  classical
  have : (fun τ : Φ.T => e * MvPolynomial.aeval (Φ.y τ) p) =
      ∑ μ ∈ p.support, (fun _ : Φ.T => e * (p.coeff μ : ℂ)) * ∏ i, yy Φ i ^ μ i := by
    funext τ
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, Finset.sum_apply, Pi.mul_apply,
      Finset.prod_apply, Pi.pow_apply, yy, mul_assoc]
    rfl
  rw [this]
  exact Subring.sum_mem _ fun μ _ => Subring.mul_mem _ (const_mem_polynomialSubring (he μ))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (coordinate_mem_polynomialFunctions i) _)
theorem mem_field_of_mem_localizedIntegers {b : ℕ} {x : ℂ} (hx : x ∈ IntegersAwayFrom₂ K₀ b) : x ∈ K₀ := by
  have : IntegersAwayFrom₂ K₀ b ≤ K₀.toSubalgebra.toSubring := Subring.closure_le.2 (by
    rintro y (rfl | ⟨hy, -⟩)
    · exact (show ((b : ℂ))⁻¹ ∈ K₀ from inv_mem (natCast_mem K₀ b))
    · exact (show y ∈ K₀ from hy))
  exact this hx
def DenominatorPowerFactor (Φ : Raw K₀ n g) : BaseFunction Φ := fun τ => (Φ.b : ℂ) ^ (cc Φ - 1) * MvPolynomial.aeval (Φ.y τ) Φ.d
theorem denominatorPowerFactor_mem_polynomialSubring (h : Std Φ K l) : DenominatorPowerFactor Φ ∈ Pol Φ K := by
  refine mul_aeval_mem_polynomialSubring _ _ fun μ => ?_
  rw [mem_localizedIntegers_one_iff]
  exact ⟨mul_mem (pow_mem (h.le (natCast_mem K₀ Φ.b)) _) (h.le (mem_field_of_mem_localizedIntegers (Φ.d.coeff μ).2)), ((cc_spec h).2 μ).1⟩
theorem denominator_eq_mul_denominatorPowerFactor (h : Std Φ K l) : bd Φ = ConstantFunctionB Φ * DenominatorPowerFactor Φ := by
  have h1 : 1 ≤ cc Φ := by have := (cc_spec h).1; omega
  funext τ
  simp only [bd, DenominatorPowerFactor, ConstantFunctionB, Pi.mul_apply]
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]
theorem denominator_mem_polynomialSubring (h : Std Φ K l) : bd Φ ∈ Pol Φ K := by
  rw [denominator_eq_mul_denominatorPowerFactor h]; exact mul_mem constantFunctionB_mem_polynomialSubring (denominatorPowerFactor_mem_polynomialSubring h)
theorem denominator_inv_mul_cancel (h : Φ.Fam l) : (bd Φ)⁻¹ * bd Φ = 1 := funext fun τ => inv_mul_cancel₀ (bd_ne h τ)
theorem inv_mul_constantFunctionB (h : Φ.Fam l) : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) * ConstantFunctionB Φ = 1 := by
  have : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.toBase.b_dvd.2.1
  funext τ; simp [ConstantFunctionB, this]

def PolynomialToFunctionHom₂ (Φ : Raw K₀ n g) : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* BaseFunction Φ :=
  MvPolynomial.eval₂Hom ((cst Φ).comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) (yy Φ)
theorem evalRingHom_comp_polynomialToFunctionHom (τ : Φ.T) :
    (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (PolynomialToFunctionHom₂ Φ) = (MvPolynomial.aeval (Φ.y τ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [PolynomialToFunctionHom₂, cst]; rfl
  · intro i; simp [PolynomialToFunctionHom₂, yy]
theorem polynomialToFunctionHom_apply₂ (p) (τ : Φ.T) : PolynomialToFunctionHom₂ Φ p τ = MvPolynomial.aeval (Φ.y τ) p :=
  RingHom.congr_fun (evalRingHom_comp_polynomialToFunctionHom τ) p
theorem eval_map_polynomialFunction_apply (p : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b))) (x : BaseFunction Φ) (τ : Φ.T) :
    ((p.map (PolynomialToFunctionHom₂ Φ)).eval x) τ = p.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (x τ) := by
  rw [Polynomial.eval_map, ← evalRingHom_comp_polynomialToFunctionHom τ]
  exact Polynomial.hom_eval₂ p (PolynomialToFunctionHom₂ Φ) (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ) x
theorem aeval_eq_eval_map_subtype (P : Polynomial (Pol Φ K)) (x : BaseFunction Φ) :
    Polynomial.aeval x P = (P.map (Pol Φ K).subtype).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
theorem eval_derivative_scaleRoots_mul {R : Type} [CommRing R] (p : Polynomial R) (s r : R) :
    (Polynomial.scaleRoots p s).derivative.eval (s * r) = s ^ (p.natDegree - 1) * p.derivative.eval r := by
  have h1 : (Polynomial.scaleRoots p s).derivative.natDegree < p.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (by rw [Polynomial.natDegree_scaleRoots]; omega)
  have h2 : p.derivative.natDegree < p.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (by omega)
  rw [Polynomial.eval_eq_sum_range' h1, Polynomial.eval_eq_sum_range' h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_scaleRoots]
  by_cases hi : i + 1 ≤ p.natDegree
  · have : p.natDegree - 1 = (p.natDegree - (i + 1)) + i := by omega
    rw [this, pow_add, mul_pow]; ring
  · have : p.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]
theorem coeffs_subset_subring_of_coeff_mem₂ (S : Subring (BaseFunction Φ)) (p : Polynomial (BaseFunction Φ)) (hp : ∀ i, p.coeff i ∈ S) :
    (↑p.coeffs : Set (BaseFunction Φ)) ⊆ S := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
  exact hp i
theorem denominatorPowerFactor_eq_pow_mul : DenominatorPowerFactor Φ = ConstantFunctionB Φ ^ (cc Φ - 1) * PolynomialToFunctionHom₂ Φ Φ.d := by
  funext τ; simp [DenominatorPowerFactor, ConstantFunctionB, polynomialToFunctionHom_apply₂]
theorem aeval_C_polynomialSubring (c : Pol Φ K) (x : BaseFunction Φ) : Polynomial.aeval x (Polynomial.C c) = c.1 := Polynomial.aeval_C _ _
theorem eval_mem_subring_of_coeff_mem₄ {S : Subring (BaseFunction Φ)} (P : Polynomial (BaseFunction Φ)) (hP : ∀ i, P.coeff i ∈ S) {x : BaseFunction Φ}
    (hx : x ∈ S) : P.eval x ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hP i) (Subring.pow_mem _ hx _)

theorem coordDeriv_zero_fun (h : Φ.Fam l) (β) : dy Φ β 0 = 0 := by
  simpa using coordDeriv_const_mul h β 0 0
theorem coordDeriv_single_const (h : Φ.Fam l) (ν : Fin n) (c : ℂ) : dy Φ (Finsupp.single ν 1) (fun _ : Φ.T => c) = 0 :=
  coordDeriv_const_of_ne_zero h (Finsupp.single_ne_zero.2 one_ne_zero) c
theorem coordDeriv_single_one (h : Φ.Fam l) (ν : Fin n) : dy Φ (Finsupp.single ν 1) 1 = 0 :=
  coordDeriv_single_const h ν 1
theorem coordDeriv_neg (h : Φ.Fam l) (β) (f : BaseFunction Φ) : dy Φ β (-f) = -dy Φ β f := by
  have e : -f = cst Φ (-1) * f := by funext τ; simp [cst]
  rw [e, coordDeriv_const_mul h]; funext τ; simp [cst]
theorem coordDeriv_sum (h : Φ.Fam l) (β) {ι : Type} (s : Finset ι) (f : ι → BaseFunction Φ) (hf : ∀ i ∈ s, f i ∈ AnalyticFunctionRing h) :
    dy Φ β (∑ i ∈ s, f i) = ∑ i ∈ s, dy Φ β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv_zero_fun h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      coordDeriv_add h β (hf a (by simp)) (Subring.sum_mem _ fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]
theorem coordDeriv_single_pow_succ (h : Φ.Fam l) (ν : Fin n) {x} (hx : x ∈ AnalyticFunctionRing h) (i : ℕ) :
    dy Φ (Finsupp.single ν 1) (x ^ (i + 1)) = ((i : BaseFunction Φ) + 1) * x ^ i * dy Φ (Finsupp.single ν 1) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ x (i + 1), coordDeriv_single_mul h ν (pow_mem hx _) hx, ih]; push_cast; ring
theorem coordDeriv_single_polynomial_eval (h : Φ.Fam l) (ν : Fin n) (P : Polynomial (BaseFunction Φ)) (hP : ∀ i, P.coeff i ∈ AnalyticFunctionRing h) {x}
    (hx : x ∈ AnalyticFunctionRing h) : dy Φ (Finsupp.single ν 1) (P.eval x) =
      ∑ i ∈ Finset.range (P.natDegree + 1 + 1), dy Φ (Finsupp.single ν 1) (P.coeff i) * x ^ i +
      P.derivative.eval x * dy Φ (Finsupp.single ν 1) x := by
  have hN : P.natDegree < P.natDegree + 1 + 1 := by omega
  have hN' : P.derivative.natDegree < P.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (by omega)
  have e : ∀ i, dy Φ (Finsupp.single ν 1) (P.coeff i * x ^ i) =
      dy Φ (Finsupp.single ν 1) (P.coeff i) * x ^ i + P.coeff i * dy Φ (Finsupp.single ν 1) (x ^ i) :=
    fun i => coordDeriv_single_mul h ν (hP i) (pow_mem hx i)
  rw [Polynomial.eval_eq_sum_range' hN, Polynomial.eval_eq_sum_range' hN',
    coordDeriv_sum h _ _ _ fun i _ => mul_mem (hP i) (pow_mem hx i)]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_range_succ' _ (P.natDegree + 1)]
  simp only [pow_zero, coordDeriv_single_one h ν, mul_zero, add_zero, Polynomial.coeff_derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_single_pow_succ h ν hx]; ring
theorem coordDeriv_mem_of_mem_closure (h : Φ.Fam l) (ν : Fin n) {s : Set (BaseFunction Φ)} {R : Subring (BaseFunction Φ)}
    (hsR : Subring.closure s ≤ R) (hR : R ≤ AnalyticFunctionRing h) (hs : ∀ x ∈ s, dy Φ (Finsupp.single ν 1) x ∈ R)
    {f} (hf : f ∈ Subring.closure s) : dy Φ (Finsupp.single ν 1) f ∈ R := by
  induction hf using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [coordDeriv_zero_fun h]; exact zero_mem _
  | one => rw [coordDeriv_single_one h]; exact zero_mem _
  | add x y hx hy ihx ihy => rw [coordDeriv_add h _ (hR (hsR hx)) (hR (hsR hy))]; exact add_mem ihx ihy
  | neg x hx ihx => rw [coordDeriv_neg h]; exact neg_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [coordDeriv_single_mul h ν (hR (hsR hx)) (hR (hsR hy))]
    exact add_mem (mul_mem ihx (hsR hy)) (mul_mem (hsR hx) ihy)
theorem coordDeriv_polynomial_mem_regular (h : Std Φ K l) (ν : Fin n) {f} (hf : f ∈ Pol Φ K) :
    dy Φ (Finsupp.single ν 1) f ∈ RegK Φ K := by
  refine coordDeriv_mem_of_mem_closure h.fam ν (s := {f | ∃ c ∈ IntegersAwayFrom₂ K 1, f = fun _ => c} ∪ Set.range (yy Φ))
    pol_le (regularSubring_le_analyticSubring h.fam) ?_ hf
  rintro x (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
  · rw [coordDeriv_single_const h.fam]; exact zero_mem _
  · rw [coordDeriv_single_coordinate h.fam]; split_ifs
    · exact one_mem _
    · exact zero_mem _

theorem exists_finset_mem_subring_closure {s : Set (BaseFunction Φ)} {x} (hx : x ∈ Subring.closure s) :
    ∃ F : Finset (BaseFunction Φ), (↑F : Set (BaseFunction Φ)) ⊆ s ∧ x ∈ Subring.closure (↑F : Set (BaseFunction Φ)) := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Subring.subset_closure (by simp)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨F, hF, hx⟩ := ihx
    obtain ⟨G, hG, hy⟩ := ihy
    refine ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG, add_mem ?_ ?_⟩
    · exact Subring.closure_mono (by simp) hx
    · exact Subring.closure_mono (by simp) hy
  | neg x _ ihx =>
    obtain ⟨F, hF, hx⟩ := ihx
    exact ⟨F, hF, neg_mem hx⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨F, hF, hx⟩ := ihx
    obtain ⟨G, hG, hy⟩ := ihy
    refine ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG, mul_mem ?_ ?_⟩
    · exact Subring.closure_mono (by simp) hx
    · exact Subring.closure_mono (by simp) hy


end MumfordTateTateForms.LG
