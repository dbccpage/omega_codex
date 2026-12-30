import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
section
open MeasureTheory Polynomial
open scoped FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
theorem char_zero_of {E : Type} [MeasurableSpace E] (μ : Measure E) (f : E → ℂ) (l : E → ℝ) (hl : Measurable l)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => Real.exp |l x| * ‖f x‖) μ)
    (h : ∀ m : ℕ, ∫ x, (l x : ℂ) ^ m * f x ∂μ = 0) : ∫ x, Complex.exp (l x * Complex.I) * f x ∂μ = 0 := by
  have s (x) : HasSum (fun m : ℕ => |l x| ^ m / m.factorial * ‖f x‖) (Real.exp |l x| * ‖f x‖) := by
    have := NormedSpace.expSeries_div_hasSum_exp |l x|
    rw [← Real.exp_eq_exp_ℝ] at this; exact this.mul_right _
  have s2 (x) : HasSum (fun m : ℕ => (l x * Complex.I) ^ m / m.factorial * f x) (Complex.exp (l x * Complex.I) * f x) := by
    have := NormedSpace.expSeries_div_hasSum_exp ((l x : ℂ) * Complex.I)
    rw [← Complex.exp_eq_exp_ℂ] at this; exact this.mul_right _
  have ms (m : ℕ) : Measurable fun x => ((l x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) :=
    (((Complex.measurable_ofReal.comp hl).mul_const _).pow_const _).div_const _
  have e (x) : ∑' m : ℕ, |l x| ^ m / m.factorial * ‖f x‖ = Real.exp |l x| * ‖f x‖ := (s x).tsum_eq
  have := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (m : ℕ) x => (l x * Complex.I) ^ m / m.factorial * f x) (f := fun x => Complex.exp (l x * Complex.I) * f x)
    (fun m x => |l x| ^ m / m.factorial * ‖f x‖)
    (fun m => (ms m).aestronglyMeasurable.mul hf)
    (fun m => .of_forall fun x => by simp)
    (.of_forall fun x => (s x).summable) (by simpa only [e] using hi)
    (.of_forall s2)
  refine this.unique ?_
  convert hasSum_zero with m
  have : ∀ x, (l x * Complex.I) ^ m / m.factorial * f x = (Complex.I ^ m / m.factorial) * ((l x : ℂ) ^ m * f x) :=
    fun x => by ring
  simp only [this, integral_const_mul, h, mul_zero]
theorem eq_zero_of_moments_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℂ) (hf : Integrable f μ)
    (hi : ∀ l : E →L[ℝ] ℝ, Integrable (fun x => Real.exp |l x| * ‖f x‖) μ)
    (h : ∀ (l : E →L[ℝ] ℝ) (m : ℕ), ∫ x, (l x : ℂ) ^ m * f x ∂μ = 0) {v : E} (hv : ContinuousAt f v) : f v = 0 := by
  let e := toEuclidean (E := E)
  have hm : Measure.map e.symm volume = Measure.addHaarScalarFactor (Measure.map e.symm volume) μ • μ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have me : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have i1 : Integrable (f ∘ e.symm) := by
    rw [← me.integrable_map_iff, hm]; exact hf.smul_measure_nnreal
  have z : 𝓕 (f ∘ e.symm) = 0 := by
    ext w
    let l : E →L[ℝ] ℝ := (-2 * Real.pi) • (innerSL ℝ w).comp e.toContinuousLinearMap
    have := char_zero_of μ f l l.continuous.measurable hf.1 (hi l) (h l)
    rw [Real.fourier_eq', Pi.zero_apply]
    have e2 := me.integral_map (μ := volume) fun x => Complex.exp (l x * Complex.I) * f x
    rw [hm, integral_smul_nnreal_measure, this, smul_zero] at e2
    rw [e2]
    congr 1; ext x; simp [l, real_inner_comm]
  have := i1.fourierInv_fourier_eq (by rw [z]; exact integrable_zero _ _ _) (v := e v)
    (ContinuousAt.comp (by simpa using hv) e.symm.continuous.continuousAt)
  rw [z, Real.fourierInv_eq] at this
  simpa using this.symm
theorem poly_eq_of_nat {p q : ℂ[X]} (N : ℕ) (h : ∀ s : ℕ, N ≤ s → p.eval (s : ℂ) = q.eval (s : ℂ)) : p = q := by
  refine eq_of_infinite_eval_eq p q (((Set.Ici_infinite N).image (f := fun s : ℕ => (s : ℂ))
    Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨s, hs, rfl⟩; exact h s hs
theorem roots_lin {n : ℕ} (a : Fin n → ℂ) : (∏ i, (X + C (a i))).roots = Finset.univ.val.map fun i => -a i := by
  have : (∏ i, (X + C (a i))) = ((Finset.univ.val.map fun i => -a i).map fun r => X - C r).prod := by
    rw [Multiset.map_map]; simp only [Function.comp_def, map_neg, sub_neg_eq_add]; rfl
  rw [this, roots_multiset_prod_X_sub_C]
theorem map_eq_of_prod_shift_eq {n : ℕ} (a a' : Fin n → ℂ) (c : ℂ) (N : ℕ)
    (h : ∀ s : ℕ, N ≤ s → ∏ i, (-(a i + c + s)) = ∏ i, (-(a' i + c + s))) :
    Finset.univ.val.map a = Finset.univ.val.map a' := by
  have : (∏ i, (X + C (a i + c))) = ∏ i, (X + C (a' i + c)) := poly_eq_of_nat N fun s hs => by
    have := h s hs
    simp only [Finset.prod_neg, mul_eq_mul_left_iff, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
      or_false] at this
    simpa [eval_prod, add_comm, add_left_comm] using this
  have := congrArg (fun p => p.roots.map fun r => -r - c) this
  simpa only [roots_lin, Multiset.map_map, Function.comp_def, neg_neg, add_sub_cancel_right] using this
open Classical in
theorem cls_eq {n : ℕ} (a a' : Fin n → ℂ) (p p' : ℂ[X]) (hp : p ≠ 0) (hp' : p' ≠ 0) (N : ℕ)
    (h : ∀ s : ℕ, N ≤ s → p.eval (s + 2 : ℂ) * p'.eval (s : ℂ) * ∏ i, (s + a i) =
      p'.eval (s + 2 : ℂ) * p.eval (s : ℂ) * ∏ i, (s + a' i)) (z : ℂ) :
    (Finset.univ.filter fun i => ∃ m : ℤ, a i = z + 2 * m).card =
      (Finset.univ.filter fun i => ∃ m : ℤ, a' i = z + 2 * m).card := by
  let Q : ℂ → Prop := fun r => ∃ m : ℤ, -r = z + 2 * m
  have sh (q : ℂ[X]) : (q.comp (C 1 * X + C 2)).roots.countP Q = q.roots.countP Q := by
    rw [← map_roots_comp_C_mul_X_add_C q 1 2 isUnit_one, Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 2; ext r
    exact ⟨fun ⟨m, h⟩ => ⟨m - 1, by push_cast; linear_combination h⟩,
      fun ⟨m, h⟩ => ⟨m + 1, by push_cast; linear_combination h⟩⟩
  have nz (q : ℂ[X]) (hq : q ≠ 0) : q.comp (C 1 * X + C 2) ≠ 0 := by
    rw [C_1, one_mul]; exact mt comp_X_add_C_eq_zero_iff.1 hq
  have nl (a : Fin n → ℂ) : (∏ i, (X + C (a i))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_add_C_ne_zero _
  have : p.comp (C 1 * X + C 2) * p' * ∏ i, (X + C (a i)) = p'.comp (C 1 * X + C 2) * p * ∏ i, (X + C (a' i)) :=
    poly_eq_of_nat N fun s hs => by simpa [eval_prod, eval_comp] using h s hs
  have := congrArg (fun p => p.roots.countP Q) this
  simp only [roots_mul (mul_ne_zero (mul_ne_zero (nz _ hp) hp') (nl a)), roots_mul (mul_ne_zero (nz _ hp) hp'),
    roots_mul (mul_ne_zero (mul_ne_zero (nz _ hp') hp) (nl a')), roots_mul (mul_ne_zero (nz _ hp') hp),
    Multiset.countP_add, sh, roots_lin, Multiset.countP_map, Q, neg_neg] at this
  exact (by omega : (Multiset.filter (fun i => ∃ m : ℤ, a i = z + 2 * m) Finset.univ.val).card =
    (Multiset.filter (fun i => ∃ m : ℤ, a' i = z + 2 * m) Finset.univ.val).card)
theorem int_poly {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (W : Submodule ℂ ℂ[X]) (hW : W.FG) (q : Y → ℂ[X])
    (hq : ∀ y, q y ∈ W) (c : Y → ℂ) (N : ℕ) (hi : ∀ s : ℕ, N ≤ s → Integrable (fun y => c y * (q y).eval (s : ℂ)) μ) :
    ∃ p : ℂ[X], ∀ s : ℕ, ∫ y, c y * (q y).eval (s : ℂ) ∂μ = p.eval (s : ℂ) := by
  classical
  obtain ⟨S, rfl⟩ := hW
  obtain ⟨d, hd⟩ := span_of_finite_le_degreeLT S.finite_toSet
  let v : Fin d → ℂ := fun i => ((N + i : ℕ) : ℂ)
  have iv : Set.InjOn v (Finset.univ : Finset (Fin d)) := fun i _ j _ e => by
    have := Nat.cast_injective e; exact Fin.ext (by omega)
  refine ⟨∑ i, C (∫ y, c y * (q y).eval (v i) ∂μ) * Lagrange.basis Finset.univ v i, fun s => ?_⟩
  have this (y) : c y * (q y).eval (s : ℂ) = ∑ i, c y * (q y).eval (v i) * (Lagrange.basis Finset.univ v i).eval (s : ℂ) := by
    conv_lhs => rw [Lagrange.eq_interpolate iv (f := q y) (by simpa using mem_degreeLT.1 (hd (hq y)))]
    simp [Lagrange.interpolate_apply, eval_finset_sum, Finset.mul_sum, mul_assoc]
  simp only [this]
  rw [integral_finset_sum _ fun i _ => (hi _ (Nat.le_add_right _ _)).mul_const _]
  simp [eval_finset_sum, integral_mul_const, v]
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open Matrix MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
theorem ex_phi {σ V : Type} [AddCommGroup V] [Module ℂ V] (D : σ → Module.End ℂ V)
    (h : ∀ p q, D p * D q = D q * D p) : ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] Module.End ℂ V, ∀ p, φ (X p) = D p := by
  letI : CommRing (Algebra.adjoin ℂ (Set.range D)) := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _; exact h p q)
  exact ⟨(Algebra.adjoin ℂ (Set.range D)).val.comp (aeval fun p =>
    (⟨D p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range D))), fun p => by simp⟩
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Pos (n : ℕ) := Fin n × Fin n
def GenericPolynomialMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Pos n) ℂ) := Matrix.of fun a b => X (a, b)
theorem det_cov {V : Type} [AddCommGroup V] [Module ℂ V] (φ : MvPolynomial (Pos n) ℂ →ₐ[ℂ] Module.End ℂ V)
    (R : Module.End ℂ V) (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a b, φ (X (a, b)) * R = R * ∑ k, ∑ l, (A k a * B b l) • φ (X (k, l))) :
    φ (GenericPolynomialMatrix n).det * R = (A.det * B.det) • (R * φ (GenericPolynomialMatrix n).det) := by
  let N := (Aᵀ.map C : Matrix _ _ (MvPolynomial (Pos n) ℂ)) * GenericPolynomialMatrix n * Bᵀ.map C
  let S : MvPolynomial (Pos n) ℂ →ₐ[ℂ] MvPolynomial (Pos n) ℂ := aeval fun p => N p.1 p.2
  have k : ∀ q, φ q * R = R * φ (S q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [← algebraMap_eq, φ.commutes, S.commutes, φ.commutes]; exact Algebra.commutes _ _
    | add p q a b => simp only [map_add, add_mul, mul_add, a, b]
    | mul_X p q a =>
      obtain ⟨x, y⟩ := q
      have : φ (S (X (x, y))) = ∑ k, ∑ l, (A k x * B y l) • φ (X (k, l)) := by
        simp only [S, N, aeval_X, mul_apply, map_apply, transpose_apply, GenericPolynomialMatrix, of_apply, Finset.sum_mul, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← map_smul, smul_eq_C_mul, map_mul C]; congr 1; ring
      rw [map_mul, map_mul, map_mul, mul_assoc, h, ← mul_assoc, a, this, mul_assoc]
  have e : S (GenericPolynomialMatrix n).det = C (A.det * B.det) * (GenericPolynomialMatrix n).det := by
    rw [AlgHom.map_det]
    have : S.mapMatrix (GenericPolynomialMatrix n) = N := by ext a b : 2; simp [S, GenericPolynomialMatrix]
    rw [this]
    simp only [N, det_mul]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det]
    simp; ring
  rw [k, e, ← smul_eq_C_mul, map_smul, mul_smul_comm]
abbrev PP (ι : Type) (n : ℕ) := MvPolynomial (ι × Pos n) ℂ
def RS (A B : ι → Matrix (Fin n) (Fin n) ℂ) : PP ι n →ₐ[ℂ] PP ι n :=
  aeval fun v => ∑ c, ∑ d, (A v.1 v.2.1 c * B v.1 d v.2.2) • X (v.1, c, d)
def DD (i j : ι) (c : ℂ) (p : Pos n) : Module.End ℂ (PP ι n) :=
  (pderiv (i, p)).toLinearMap - c • LinearMap.mulLeft ℂ (X (j, p))
theorem DD_apply (i j : ι) (c : ℂ) (p : Pos n) (P : PP ι n) :
    DD i j c p P = pderiv (i, p) P - c • (X (j, p) * P) := rfl
theorem pderiv_pderiv_comm₃ {σ : Type} (p q : σ) (P : MvPolynomial σ ℂ) : pderiv p (pderiv q P) = pderiv q (pderiv p P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, a, b]
  | mul_X P r a =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, a, pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ring
theorem DD_mul_comm (i j : ι) (c : ℂ) (p q : Pos n) : DD i j c p * DD i j c q = DD i j c q * DD i j c p := by
  refine LinearMap.ext fun P => ?_
  simp only [Module.End.mul_apply, DD_apply, map_sub, Derivation.map_smul, Derivation.leibniz, smul_eq_mul,
    pderiv_pderiv_comm₃ (i, p) (i, q), pderiv_X, Pi.single_apply, Prod.mk.injEq, smul_eq_C_mul, eq_comm (a := p) (b := q), pderiv_C]
  ring
theorem pderiv_RS (A B : ι → Matrix (Fin n) (Fin n) ℂ) (i : ι) (a b : Fin n) (P : PP ι n) :
    pderiv (i, a, b) (RS A B P) = ∑ k, ∑ l, (A i k a * B i b l) • RS A B (pderiv (i, k, l) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [RS]
  | add p q a b => simp only [map_add, a, b, smul_add, Finset.sum_add_distrib]
  | mul_X P r h =>
    obtain ⟨j, x, y⟩ := r
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, h, smul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_smul_comm]
    congr 1
    simp only [← mul_smul_comm, ← Finset.mul_sum]
    congr 1
    by_cases e : j = i
    · subst e
      simp [RS, pderiv_X, Pi.single_apply, ite_and, apply_ite]
    · simp [RS, pderiv_X, Pi.single_apply, e]
theorem DD_mul_RS (A B : ι → Matrix (Fin n) (Fin n) ℂ) (i j : ι) (c : ℂ) (hA : (A i)ᵀ * A j = 1)
    (hB : B j * (B i)ᵀ = 1) (a b : Fin n) : DD i j c (a, b) * (RS A B).toLinearMap =
      (RS A B).toLinearMap * ∑ k, ∑ l, (A i k a * B i b l) • DD i j c (k, l) := by
  refine LinearMap.ext fun P => ?_
  have e : (X (j, a, b) : PP ι n) = ∑ k, ∑ l, (A i k a * B i b l) • RS A B (X (j, k, l)) := by
    let Y : Matrix (Fin n) (Fin n) (PP ι n) := Matrix.of fun a b => X (j, a, b)
    have : Y = ((A i)ᵀ.map C : Matrix _ _ (PP ι n)) * ((A j).map C * Y * (B j).map C : Matrix (Fin n) (Fin n) (PP ι n)) * (B i)ᵀ.map C := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ ((B j).map C), ← Matrix.map_mul, ← Matrix.map_mul,
        hA, hB, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
    refine (congrFun (congrFun this a) b).trans ?_
    rw [mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((A j).map C * Y * (B j).map C : Matrix _ _ (PP ι n)) k l = RS A B (X (j, k, l)) := by
      simp only [RS, aeval_X, mul_apply, map_apply, Y, of_apply, Finset.sum_mul, smul_eq_C_mul, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; simp [smul_eq_C_mul]; ring
  simp only [Module.End.mul_apply, DD_apply, AlgHom.toLinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, map_sub, map_mul, pderiv_RS, smul_sub, Finset.sum_sub_distrib]
  rw [e]
  simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_comm c]
def ell (M : Pos n → (ι → ℕ) → ℂ) : PP ι n →ₗ[ℂ] ℂ :=
  (basisMonomials (ι × Pos n) ℂ).constr ℂ fun m => ∏ p, M p fun i => m (i, p)
theorem ell_mon (M : Pos n → (ι → ℕ) → ℂ) (m) (a : ℂ) : ell M (monomial m a) = a * ∏ p, M p fun i => m (i, p) := by
  have : (monomial m a : PP ι n) = a • basisMonomials (ι × Pos n) ℂ m := by simp [smul_monomial]
  rw [this, map_smul, ell, Module.Basis.constr_basis, smul_eq_mul]
def MomentShiftOperator (i j : ι) (c : ℂ) (M : (ι → ℕ) → ℂ) (m : ι → ℕ) : ℂ :=
  m i * M (m - Pi.single i 1) - c * M (m + Pi.single j 1)
theorem ell_DD_eq_momentShift (M : Pos n → (ι → ℕ) → ℂ) (i j : ι) (c : ℂ) (p : Pos n) (P : PP ι n) :
    ell M (DD i j c p P) = ell (Function.update M p (MomentShiftOperator i j c (M p))) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q a b => simp only [map_add, a, b]
  | monomial m a =>
    have e : (X (j, p) * monomial m a : PP ι n) = monomial (m + Finsupp.single (j, p) 1) a := by
      rw [X, monomial_mul, add_comm, one_mul]
    rw [DD_apply, e, pderiv_monomial, map_sub, map_smul, ell_mon, ell_mon, ell_mon]
    simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), Function.update_self, MomentShiftOperator]
    have e1 : ∏ q ∈ Finset.univ.erase p, M q (fun i_1 => (m - Finsupp.single (i, p) 1 : _ →₀ ℕ) (i_1, q)) =
        ∏ q ∈ Finset.univ.erase p, M q fun i => m (i, q) := Finset.prod_congr rfl fun q hq => by
      congr 1; ext i'; simp [Finsupp.single_apply, (Finset.ne_of_mem_erase hq).symm]
    have e2 : ∏ q ∈ Finset.univ.erase p, M q (fun i_1 => (m + Finsupp.single (j, p) 1 : _ →₀ ℕ) (i_1, q)) =
        ∏ q ∈ Finset.univ.erase p, M q fun i => m (i, q) := Finset.prod_congr rfl fun q hq => by
      congr 1; ext i'; simp [Finsupp.single_apply, (Finset.ne_of_mem_erase hq).symm]
    have e3 : ∏ q ∈ Finset.univ.erase p, Function.update M p (MomentShiftOperator i j c (M p)) q (fun i_1 => m (i_1, q)) =
        ∏ q ∈ Finset.univ.erase p, M q fun i => m (i, q) := Finset.prod_congr rfl fun q hq => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have e4 : (fun i_1 => (m - Finsupp.single (i, p) 1 : _ →₀ ℕ) (i_1, p)) = (fun i => m (i, p)) - Pi.single i 1 := by
      ext i'; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have e5 : (fun i_1 => (m + Finsupp.single (j, p) 1 : _ →₀ ℕ) (i_1, p)) = (fun i => m (i, p)) + Pi.single j 1 := by
      ext i'; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [e1, e2, e3, e4, e5, smul_eq_mul]; ring
theorem ell_prod (i j : ι) (c : ℂ) (φ : MvPolynomial (Pos n) ℂ →ₐ[ℂ] Module.End ℂ (PP ι n))
    (hφ : ∀ p, φ (X p) = DD i j c p) (s : Finset (Pos n)) (M : Pos n → (ι → ℕ) → ℂ) (P : PP ι n) :
    ell M (φ (∏ p ∈ s, X p) P) = ell (fun p => if p ∈ s then MomentShiftOperator i j c (M p) else M p) P := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | insert p s h a =>
    rw [Finset.prod_insert h, map_mul, Module.End.mul_apply, hφ, ell_DD_eq_momentShift, a]
    congr 2; ext q : 1
    by_cases e : q = p
    · subst e; simp [h]
    · simp [e]
theorem ell_ext {M M' : Pos n → (ι → ℕ) → ℂ} {t : ℂ} (h : ∀ m : Pos n → ι → ℕ, ∏ p, M p (m p) = t * ∏ p, M' p (m p))
    (P : PP ι n) : ell M P = t * ell M' P := by
  induction P using MvPolynomial.induction_on' with
  | add p q a b => simp only [map_add, a, b, mul_add]
  | monomial m a => rw [ell_mon, ell_mon, h fun p i => m (i, p)]; ring
theorem ell_det (i j : ι) (c : ℂ) (φ : MvPolynomial (Pos n) ℂ →ₐ[ℂ] Module.End ℂ (PP ι n))
    (hφ : ∀ p, φ (X p) = DD i j c p) (M M' : Pos n → (ι → ℕ) → ℂ) (lam : Fin n → ℂ)
    (h0 : ∀ a b, a < b → MomentShiftOperator i j c (M (a, b)) = 0) (h1 : ∀ a m, MomentShiftOperator i j c (M (a, a)) m = lam a * M' (a, a) m)
    (h2 : ∀ a b, a ≠ b → M (a, b) = M' (a, b)) (P : PP ι n) :
    ell M (φ (GenericPolynomialMatrix n).det P) = (∏ a, lam a) * ell M' P := by
  have e (σ : Equiv.Perm (Fin n)) : ∏ a, GenericPolynomialMatrix n (σ a) a = ∏ p ∈ Finset.univ.image fun a => (σ a, a), X p := by
    rw [Finset.prod_image fun a _ b _ h => (Prod.mk.inj h).2]; rfl
  rw [det_apply', map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single 1]
  · rw [e]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, ell_prod i j c φ hφ]
    refine ell_ext (fun m => ?_) P
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← mul_assoc,
      ← h1]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun b hb => ?_
      have := (Finset.ne_of_mem_erase hb).symm
      rw [← h2 a b this, if_neg]; simp [this, this.symm]
  · intro σ _ hσ
    have : ∃ a, σ a < a := by
      by_contra k
      push Not at k
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun a : Fin n => a.val) (g := fun a => (σ a).val)
        fun a _ => k a).1 (Equiv.sum_comp σ fun a => a.val).symm
      exact hσ (Equiv.ext fun a => (Fin.ext (this a (Finset.mem_univ _))).symm)
    obtain ⟨a, ha⟩ := this
    rw [map_mul, map_intCast, Module.End.mul_apply, Module.End.intCast_apply, map_zsmul, e, ell_prod i j c φ hφ,
      ell_ext (t := 0) (M' := M), zero_mul, smul_zero]
    intro m
    rw [zero_mul]
    refine Finset.prod_eq_zero (Finset.mem_univ (σ a, a)) ?_
    rw [if_pos (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩), h0 _ _ ha]; rfl
  · simp
theorem ex_W (P : PP ι n) : ∃ W : Submodule ℂ (PP ι n), W.FG ∧ ∀ A B, RS A B P ∈ W := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.span ℂ {C a}, Submodule.fg_span_singleton _, fun A B => by
      rw [← algebraMap_eq, AlgHom.commutes]; exact Submodule.mem_span_singleton_self _⟩
  | add p q a b =>
    obtain ⟨W, a, a'⟩ := a; obtain ⟨W', b, b'⟩ := b
    exact ⟨W ⊔ W', a.sup b, fun A B => by rw [map_add]; exact Submodule.add_mem_sup (a' _ _) (b' _ _)⟩
  | mul_X p q a =>
    obtain ⟨W, a, a'⟩ := a
    refine ⟨W * .span ℂ (Set.range X), a.mul (Submodule.fg_span (Set.finite_range _)), fun A B => ?_⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (a' _ _) ?_
    simp only [RS, aeval_X]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩)
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open MeasureTheory Set Complex
open scoped Real
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem natCast_mul_natCast_cpow_aux {r : ℝ} (hr : 0 < r) (z : ℂ) : (r : ℂ) ^ (2 * z) = ((r : ℂ) ^ 2) ^ z := by
  rw [sq, mul_cpow_ofReal_nonneg hr.le hr.le, two_mul, cpow_add _ _ (ofReal_ne_zero.2 hr.ne')]
theorem rad {a : ℂ} (ha : 0 < a.re) :
    ∫ r : ℝ in Ioi 0, (r : ℂ) ^ (a - 1) * cexp (-π * (r : ℂ) ^ 2) = Gammaℝ a / 2 := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi (a := a / 2) (r := π) (by simpa using ha) Real.pi_pos
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) two_pos] at h
  rw [Gammaℝ_def, neg_div, cpow_neg, ← inv_cpow _ _ (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne),
    ← one_div, ← h, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
  have e : ((r ^ (2 : ℝ) : ℝ) : ℂ) ^ (a / 2 - 1) = (r : ℂ) ^ (a - 2) := by
    rw [Real.rpow_two, ofReal_pow, ← natCast_mul_natCast_cpow_aux hr]; congr 1; push_cast; ring
  have e2 : (r : ℂ) ^ (a - 1) = r * (r : ℂ) ^ (a - 2) := by
    rw [show a - 1 = 1 + (a - 2) by ring, cpow_add _ _ r0, cpow_one]
  simp only [e, e2, real_smul]
  norm_num; ring
theorem tate_integral_gaussian_complex (k : ℤ) {v : ℂ} (hv : 0 ≤ v.re) :
    ∫ z : ℂ, cexp (-π * (‖z‖ : ℂ) ^ 2) * chC k v z = if k = 0 then π * Gammaℝ (2 * v + 2) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (g := fun p : ℝ × ℝ => ((p.1 : ℂ) ^ (2 * v + 2 - 1) * cexp (-π * (p.1 : ℂ) ^ 2)) * cexp (k * I * p.2)),
    setIntegral_prod_mul (fun r : ℝ => (r : ℂ) ^ (2 * v + 2 - 1) * cexp (-π * (r : ℂ) ^ 2)) fun θ : ℝ => cexp (k * I * θ),
    rad (by simp; linarith), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  · split_ifs with h
    · simp [h]; ring
    · rw [integral_exp_mul_complex (by simpa using h)]
      have : cexp (k * I * (π : ℝ)) = cexp (k * I * (-π : ℝ)) := by
        rw [exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩
      rw [this]; simp
  · rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [chC, norm_polarCoord_symm, abs_of_pos hr, real_smul]
    rw [Complex.polarCoord_symm_apply, mul_div_cancel_left₀ _ r0, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_int_mul,
      show 2 * v + 2 - 1 = 1 + 2 * v by ring, cpow_add _ _ r0, cpow_one, show (k : ℂ) * (θ * I) = k * I * θ by ring]
    ring
theorem tate_integral_gaussian_real (e : ℕ) {v : ℂ} (hv : 0 ≤ v.re) :
    ∫ t : ℝ, cexp (-π * (‖t‖ : ℂ) ^ 2) * chR e v t = if Even e then Gammaℝ (v + 1) else 0 := by
  let f : ℝ → ℂ := fun t => cexp (-π * (‖t‖ : ℂ) ^ 2) * chR e v t
  have p : EqOn f (fun r : ℝ => (r : ℂ) ^ (v + 1 - 1) * cexp (-π * (r : ℂ) ^ 2)) (Ioi 0) := fun r hr => by
    have hr : 0 < r := hr
    simp [f, chR, hr, abs_of_pos hr, mul_comm]
  have q (t) : f (-t) = (-1) ^ e * f t := by
    simp only [f, chR, norm_neg, abs_neg, Left.sign_neg, SignType.coe_neg, ofReal_neg]; rw [neg_pow]; ring
  have i : IntegrableOn f (Ioi 0) := by
    rw [integrableOn_congr_fun p measurableSet_Ioi]
    by_contra k
    have := rad (a := v + 1) (by simp; linarith)
    rw [integral_undef k] at this
    exact Gammaℝ_ne_zero_of_re_pos (s := v + 1) (by simp; linarith) (by linear_combination -2 * this)
  have i' : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self volume]
    refine (MeasurableEmbedding.integrableOn_map_iff (Homeomorph.neg ℝ).measurableEmbedding).2 ?_
    show IntegrableOn (fun x => f (-x)) (Neg.neg ⁻¹' Iic 0)
    simp only [Function.comp_def, q, neg_preimage, neg_Iic, neg_zero]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 i).const_mul _
  show ∫ t, f t = _
  rw [← intervalIntegral.integral_Iic_add_Ioi i' i, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp only [q, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi p, rad (by simp; linarith)]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
def gaussianMoment {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (lam : Measure 𝕜) (τ : ι → 𝕜 →+* ℂ) (ψ : 𝕜 → ℂ) (m : ι → ℕ) : ℂ :=
  ∫ t, (∏ i, τ i t ^ m i) * (cexp (-π * (‖t‖ : ℂ) ^ 2) * ψ t) ∂lam
def τR : Unit → ℝ →+* ℂ := fun _ => ofRealHom
def τC : Bool → ℂ →+* ℂ := fun b => if b then RingHom.id ℂ else starRingEnd ℂ
theorem pow_eq_chR (m : ℕ) {t : ℝ} (h : t ≠ 0) : (t : ℂ) ^ m = chR m m t := by
  rw [chR, cpow_natCast, ← mul_pow, ← ofReal_mul, sign_mul_abs]
theorem gaussian_moment_real (e : ℕ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℝ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chR e v t) (m) :
    gaussianMoment volume τR ψ m = if Even (m () + e) then Gammaℝ (m () + v + 1) else 0 := by
  rw [← tate_integral_gaussian_real _ (by simp; positivity), gaussianMoment]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  rw [← Loc.chR_mul _ _ _ _ ht, ← pow_eq_chR _ ht, h t ht]; simp [τR]; ring
theorem chC_pow (m m' : ℕ) {t : ℂ} (h : t ≠ 0) : t ^ m * (starRingEnd ℂ) t ^ m' = chC (m - m') ((m + m') / 2) t := by
  have r0 : (‖t‖ : ℂ) ≠ 0 := by simpa using h
  have e : (starRingEnd ℂ) t = (‖t‖ : ℂ) ^ 2 / t := by rw [← mul_conj', mul_div_cancel_left₀ _ h]
  rw [chC, show 2 * (((m : ℂ) + m') / 2) = ((m + m' : ℕ) : ℂ) by push_cast; ring, cpow_natCast, e,
    zpow_sub₀ (div_ne_zero h r0), zpow_natCast, zpow_natCast]
  simp only [div_pow]; field_simp; ring
theorem gaussian_moment_complex (k : ℤ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℂ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chC k v t) (m) :
    gaussianMoment volume τC ψ m = if (m true : ℤ) - m false + k = 0 then π * Gammaℝ (m true + m false + 2 * v + 2) else 0 := by
  rw [show (m true + m false + 2 * v + 2 : ℂ) = 2 * ((m true + m false) / 2 + v) + 2 by ring,
    ← tate_integral_gaussian_complex _ (by simp; positivity), gaussianMoment]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with t ht
  rw [← Loc.chC_mul _ _ _ _ ht, ← chC_pow _ _ ht, h t ht]; simp [τC]; ring
theorem G2 {s : ℂ} (hs : s ≠ 0) : π * Gammaℝ (s + 2) = Gammaℝ s * s / 2 := by
  rw [Gammaℝ_add_two hs]; field_simp [ofReal_ne_zero.2 Real.pi_pos.ne']
theorem DsR (e : ℕ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℝ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chR e v t) (m)
    (hm : m () = 0 → v = 0 → Even e) : MomentShiftOperator () () (2 * π) (gaussianMoment volume τR ψ) m =
      -v * if Even (m () + e + 1) then Gammaℝ (m () + v) else 0 := by
  simp only [MomentShiftOperator, gaussian_moment_real e hv ψ h, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
  by_cases z : (m () : ℂ) + v = 0
  · have := congrArg re z
    simp only [add_re, natCast_re, zero_re] at this
    have m0 : m () = 0 := by exact_mod_cast (show (m () : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) (m ())])
    have v0 : v = 0 := by simpa [m0] using z
    have := hm m0 v0
    simp [m0, v0, add_comm 1 e, Nat.even_add_one, this]
  have g := G2 z
  generalize m () = j at *
  rcases j with _ | j
  · simp only [add_comm 1 e, zero_add] at *
    split_ifs <;> simp at * <;> (rw [show 1 + v + 1 = v + 2 by ring]; linear_combination 2 * g)
  · simp only [Nat.add_sub_cancel, show Even (j + 1 + 1 + e) ↔ Even (j + e) by grind,
      show Even (j + 1 + e + 1) ↔ Even (j + e) by grind]
    split_ifs
    · push_cast at *
      rw [show (j : ℂ) + v + 1 = j + 1 + v by ring, show (j : ℂ) + 1 + 1 + v + 1 = j + 1 + v + 2 by ring]
      linear_combination -2 * g
    · simp
theorem DsC (k : ℤ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℂ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chC k v t) (m) :
    MomentShiftOperator true false π (gaussianMoment volume τC ψ) m = -(v + k / 2) *
      if (m true : ℤ) - m false + k - 1 = 0 then π * Gammaℝ (m true + m false + 2 * v + 1) else 0 := by
  simp only [MomentShiftOperator, gaussian_moment_complex k hv ψ h, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne Bool.false_ne_true,
    Pi.single_eq_of_ne Bool.false_ne_true.symm, add_zero, Nat.sub_zero]
  generalize m true = j; generalize m false = l
  have z : (j : ℂ) + l + 2 * v + 1 ≠ 0 := fun z => by
    have := congrArg re z
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) l]
  have g := G2 z
  by_cases c : (j : ℤ) - l + k - 1 = 0
  · have c' : (j : ℂ) - l + k - 1 = 0 := by exact_mod_cast c
    rw [if_pos c, if_pos (show (j : ℤ) - (l + 1 : ℕ) + k = 0 by omega),
      show (j : ℂ) + (l + 1 : ℕ) + 2 * v + 2 = j + l + 2 * v + 1 + 2 by push_cast; ring, g]
    rcases j with _ | j
    · simp only [Nat.cast_zero, zero_mul] at *
      linear_combination (π * Gammaℝ (0 + l + 2 * v + 1) / 2) * c'
    · rw [if_pos (by omega), show ((j + 1 - 1 : ℕ) : ℂ) + l + 2 * v + 2 = (j + 1 : ℕ) + l + 2 * v + 1 by
        push_cast; ring]
      linear_combination (π * Gammaℝ ((j + 1 : ℕ) + l + 2 * v + 1) / 2) * c'
  · rw [if_neg c, if_neg (show ¬ (j : ℤ) - (l + 1 : ℕ) + k = 0 by omega)]
    rcases j with _ | j
    · simp
    · rw [if_neg (by omega)]; simp
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev Mt (𝕜 : Type) (n : ℕ) := Fin n → Fin n → 𝕜
instance zSC : SecondCountableTopology (G 𝕜 n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Mt 𝕜 n))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
def IsSubexponentialIn {α : Type} (q : α → ℝ) (f : α → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (ε * q x)
section
variable {α : Type} {q : α → ℝ} {f g : α → ℂ}
theorem IsSubexponentialIn.const (h : ∀ x, 0 ≤ q x) (c : ℂ) : IsSubexponentialIn q fun _ => c := fun ε e => ⟨‖c‖, norm_nonneg _, fun x =>
  le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg e.le (h x)))⟩
theorem IsSubexponentialIn.add (a : IsSubexponentialIn q f) (b : IsSubexponentialIn q g) : IsSubexponentialIn q fun x => f x + g x := fun ε e => by
  obtain ⟨C, c, a⟩ := a ε e; obtain ⟨D, d, b⟩ := b ε e
  exact ⟨C + D, by positivity, fun x => (norm_add_le _ _).trans (by linarith [a x, b x])⟩
theorem IsSubexponentialIn.mul (a : IsSubexponentialIn q f) (b : IsSubexponentialIn q g) : IsSubexponentialIn q fun x => f x * g x := fun ε e => by
  obtain ⟨C, c, a⟩ := a (ε / 2) (by positivity); obtain ⟨D, d, b⟩ := b (ε / 2) (by positivity)
  refine ⟨C * D, by positivity, fun x => ?_⟩
  rw [norm_mul, show ε * q x = ε / 2 * q x + ε / 2 * q x by ring, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (a x) (b x) (norm_nonneg _) (by positivity)
theorem IsSubexponentialIn.prod {ι : Type} (h : ∀ x, 0 ≤ q x) (s : Finset ι) {f : ι → α → ℂ} (a : ∀ i, IsSubexponentialIn q (f i)) :
    IsSubexponentialIn q fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSubexponentialIn.const h 1
  | insert i s k b => simpa only [Finset.prod_insert k] using (a i).mul b
theorem IsSubexponentialIn.comp {β : Type} {q' : β → ℝ} (a : IsSubexponentialIn q f) (t : β → α) (h : ∀ x, q (t x) ≤ q' x) : IsSubexponentialIn q' fun x => f (t x) :=
  fun ε e => by
    obtain ⟨C, c, a⟩ := a ε e
    exact ⟨C, c, fun x => (a _).trans (by gcongr; exact h x)⟩
theorem IsSubexponentialIn.mono (a : IsSubexponentialIn q f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) : IsSubexponentialIn q g := fun ε e => by
  obtain ⟨C, c, a⟩ := a ε e
  exact ⟨C, c, fun x => (h x).trans (a _)⟩
theorem IsSubexponentialIn.exp (r : α → ℝ) (h : ∀ x, r x ^ 2 ≤ q x) (c : ℝ) : IsSubexponentialIn q fun x => (Real.exp (c * r x) : ℝ) := fun ε e => by
  refine ⟨Real.exp (c ^ 2 / (4 * ε)), (Real.exp_pos _).le, fun x => ?_⟩
  rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have : c * r x ≤ c ^ 2 / (4 * ε) + ε * r x ^ 2 := by
    have : 0 ≤ (c - 2 * ε * r x) ^ 2 / (4 * ε) := by positivity
    have e2 : (c - 2 * ε * r x) ^ 2 / (4 * ε) = c ^ 2 / (4 * ε) + ε * r x ^ 2 - c * r x := by field_simp; ring
    linarith
  nlinarith [h x]
end
theorem IsSubexponentialIn.pw (ψ : 𝕜 → ℂ) {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖ψ t‖ ≤ ‖t‖ ^ r) : IsSubexponentialIn (fun t : 𝕜 => ‖t‖ ^ 2) ψ :=
  (IsSubexponentialIn.exp (fun t : 𝕜 => ‖t‖) (fun _ => le_rfl) r).mono fun t => (h t).trans (by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith [Real.add_one_le_exp ‖t‖]) hr)
def qq (x : Mt 𝕜 n) : ℝ := ∑ p : Pos n, ‖x p.1 p.2‖ ^ 2
theorem qq_nonneg (x : Mt 𝕜 n) : 0 ≤ qq x := by unfold qq; positivity
theorem norm_entry_sq_le_qq (x : Mt 𝕜 n) (a b) : ‖x a b‖ ^ 2 ≤ qq x :=
  Finset.single_le_sum (f := fun p : Pos n => ‖x p.1 p.2‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (a, b))
theorem norm_sq_le_qq (x : Mt 𝕜 n) : ‖x‖ ^ 2 ≤ qq x := by
  rw [← Real.sq_sqrt (qq_nonneg x)]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun b => Real.le_sqrt_of_sq_le (norm_entry_sq_le_qq x a b)
theorem continuous_squareArrayFunction : Continuous (qq : Mt 𝕜 n → ℝ) := by unfold qq; fun_prop
theorem qq_eq_trace (x : Matrix (Fin n) (Fin n) 𝕜) : (qq (of.symm x) : 𝕜) = trace (xᴴ * x) := by
  simp only [qq, trace, diag, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, RCLike.star_def, RCLike.conj_mul,
    of_symm_apply]
  rw [Finset.sum_comm]; push_cast; rfl
def sw (A B : Matrix (Fin n) (Fin n) 𝕜) (x : Mt 𝕜 n) : Mt 𝕜 n := of.symm (A * of x * B)
theorem of_sw_eq_mul_mul (A B : Matrix (Fin n) (Fin n) 𝕜) (x : Mt 𝕜 n) : of (sw A B x) = A * of x * B := rfl
theorem qq_sw_of_unitary {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (x) : qq (sw A B x) = qq x := by
  have := qq_eq_trace (A * of x * B)
  rw [conjTranspose_mul, conjTranspose_mul, show Bᴴ * ((of x)ᴴ * Aᴴ) * (A * of x * B) =
    Bᴴ * ((of x)ᴴ * (Aᴴ * A) * of x * B) by simp only [Matrix.mul_assoc], hA, trace_mul_comm, Matrix.mul_assoc _ B,
    mul_eq_one_comm.1 hB, Matrix.mul_one, Matrix.mul_one, ← qq_eq_trace] at this
  exact RCLike.ofReal_injective this
theorem continuous_sw₃ : Continuous fun p : (Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜) × Mt 𝕜 n =>
    sw p.1.1 p.1.2 p.2 :=
  ((continuous_fst.comp continuous_fst).matrix_mul continuous_snd).matrix_mul (continuous_snd.comp continuous_fst)
theorem mp_left (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] {A : G 𝕜 n} (hA : A ∈ MaximalCompactGL 𝕜 n) :
    μ.map (sw A.val 1) = μ := by
  let L : Mt 𝕜 n ≃ₗ[𝕜] Mt 𝕜 n :=
    { toFun := sw A.val 1, invFun := sw (A⁻¹).val 1
      map_add' := fun x y => of.injective <| by
        show A.val * (of x + of y) * 1 = A.val * of x * 1 + A.val * of y * 1
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => of.injective <| by
        show A.val * (c • of x) * 1 = c • (A.val * of x * 1)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun x => of.injective <| by
        show (A⁻¹).val * (A.val * of x * 1) * 1 = of x
        simp
      right_inv := fun x => of.injective <| by
        show A.val * ((A⁻¹).val * of x * 1) * 1 = of x
        simp }
  have : (μ.map (sw A.val 1)).IsAddHaarMeasure := inferInstanceAs (μ.map L.toContinuousLinearEquiv).IsAddHaarMeasure
  have e := Measure.isAddLeftInvariant_eq_smul (μ.map (sw A.val 1)) μ
  have o : IsOpen {x : Mt 𝕜 n | qq x < 1} := isOpen_lt continuous_squareArrayFunction continuous_const
  have e2 := congrArg (fun m : Measure _ => m {x : Mt 𝕜 n | qq x < 1}) e
  have p : μ {x : Mt 𝕜 n | qq x < 1} ≠ 0 := o.measure_ne_zero μ ⟨0, by simp [qq]⟩
  have f : μ {x : Mt 𝕜 n | qq x < 1} ≠ ⊤ := ((measure_mono fun x hx => mem_closedBall_zero_iff.2
    (by have := norm_sq_le_qq x; have : qq x < 1 := hx; nlinarith [norm_nonneg x])).trans_lt
      (measure_closedBall_lt_top (x := 0) (r := 1))).ne
  have ms : Measurable (sw A.val 1 : Mt 𝕜 n → _) := L.toContinuousLinearEquiv.continuous.measurable
  simp only [Measure.map_apply ms o.measurableSet, Set.preimage_setOf_eq,
    qq_sw_of_unitary (Loc.mem_unitaryMaximalCompact.1 hA) (show (1 : Matrix _ _ 𝕜)ᴴ * 1 = 1 by simp), Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at e2
  have : (Measure.addHaarScalarFactor (μ.map (sw A.val 1)) μ : ENNReal) = 1 :=
    (ENNReal.mul_left_inj p f).1 (by rw [one_mul]; exact e2.symm)
  rw [e, ENNReal.coe_eq_one.1 this, one_smul]
open Classical in
def un (x : Mt 𝕜 n) : G 𝕜 n := if h : (of x).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero (of x) h else 1
theorem un_of_symm_val (g : G 𝕜 n) : un (of.symm g.val) = g := by
  rw [un, dif_pos (show (of (of.symm g.val)).det ≠ 0 from g.det_ne_zero)]; exact Units.ext rfl
theorem val_un_of_det_ne_zero {x : Mt 𝕜 n} (h : (of x).det ≠ 0) : (un x).val = of x := by rw [un, dif_pos h]; rfl
theorem det_cont : Continuous fun x : Mt 𝕜 n => (of x).det := continuous_id.matrix_det
theorem continuousOn_un : ContinuousOn (un : Mt 𝕜 n → _) {x | (of x).det ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict, Units.continuous_iff]
  have c : Continuous fun x : {x : Mt 𝕜 n | (of x).det ≠ 0} => of x.1 := continuous_subtype_val
  constructor
  · exact c.congr fun x => (val_un_of_det_ne_zero x.2).symm
  · refine Continuous.congr (f := fun x => (of x.1).det⁻¹ • (of x.1).adjugate)
      ((c.matrix_det.inv₀ fun x => x.2).smul c.matrix_adjugate) fun x => ?_
    rw [Set.restrict_apply, Matrix.coe_units_inv, val_un_of_det_ne_zero x.2, Matrix.inv_def, Ring.inverse_eq_inv']
theorem det_open : IsOpen {x : Mt 𝕜 n | (of x).det ≠ 0} := isOpen_ne_fun det_cont continuous_const
theorem measurable_un : Measurable (un : Mt 𝕜 n → _) := by
  classical
  have := ContinuousOn.measurable_piecewise (continuousOn_un (𝕜 := 𝕜) (n := n)) (continuousOn_const (c := 1)) det_open.measurableSet
  convert this using 1
  ext1 x
  by_cases h : (of x).det ≠ 0
  · rw [Set.piecewise_eq_of_mem _ _ _ (by exact h)]
  · rw [Set.piecewise_eq_of_notMem _ _ _ (by exact h), un, dif_neg h]
def um (b : UpperTriangularIndex n → 𝕜) : Mt 𝕜 n := of.symm (uM b)
theorem of_um_eq_uM (b : UpperTriangularIndex n → 𝕜) : of (um b) = uM b := rfl
theorem continuous_um₂ : Continuous (um : (UpperTriangularIndex n → 𝕜) → Mt 𝕜 n) :=
  continuous_pi fun a => continuous_pi fun b => by
    show Continuous fun x => uM x a b
    unfold uM; split_ifs <;> fun_prop
theorem blockTriangular_uM (b : UpperTriangularIndex n → 𝕜) : (uM b).BlockTriangular id := fun a c h => dif_neg (not_le.2 h)
theorem uM_apply_diag (b : UpperTriangularIndex n → 𝕜) (a) : uM b a a = b ⟨(a, a), le_rfl⟩ := dif_pos le_rfl
theorem prod_pos (h : Pos n → 𝕜 → ℂ) (b : UpperTriangularIndex n → 𝕜) : ∏ p : Pos n, h p (um b p.1 p.2) =
    (∏ p : UpperTriangularIndex n, h p.1 (b p)) * ∏ p : {p : Pos n // ¬ p.1 ≤ p.2}, h p.1 0 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype fun p : Pos n => p.1 ≤ p.2]
  congr 1
  · exact Finset.prod_congr rfl fun p _ => by rw [show um b p.1.1 p.1.2 = _ from dif_pos p.2]
  · exact Finset.prod_congr rfl fun p _ => by rw [show um b p.1.1 p.1.2 = _ from dif_neg p.2]
def jac (b : UpperTriangularIndex n → 𝕜) : ℝ≥0 := ∏ a : Fin n, ‖b ⟨(a, a), le_rfl⟩‖₊ ^ (dk 𝕜 * a.val)
theorem jac_meas : Measurable (jac : (UpperTriangularIndex n → 𝕜) → _) := by unfold jac; fun_prop
theorem val_cont : Continuous fun k : MaximalCompactGL 𝕜 n => k.1.val := Units.continuous_val.comp continuous_subtype_val
theorem measurePreserving_iwasawa (h : IwasawaLebesgueMeasure 𝕜) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ MeasurePreserving (fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => sw 1 p.1.1.val (um p.2))
      ((hm _).prod (β.withDensity fun b => (c * jac b : ℝ≥0))) μ := by
  obtain ⟨c, c0, h⟩ := h n μ β inferInstance inferInstance
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have ms : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => sw 1 p.1.1.val (um p.2) :=
    (continuous_sw₃.comp ((continuous_const.prodMk (val_cont.comp continuous_fst)).prodMk
      (continuous_um₂.comp continuous_snd))).measurable
  refine ⟨c, c0, ms, Measure.ext fun s hs => ?_⟩
  have mi : Measurable (s.indicator (1 : Mt 𝕜 n → ENNReal)) := measurable_one.indicator hs
  have mj : Measurable fun b : UpperTriangularIndex n → 𝕜 => ((c * jac b : ℝ≥0) : ENNReal) := (jac_meas.const_mul c).coe_nnreal_ennreal
  have m2 : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => s.indicator (1 : Mt 𝕜 n → ENNReal) (sw 1 p.1.1.val (um p.2)) :=
    mi.comp ms
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, h _ mi, lintegral_map mi ms,
    lintegral_prod_symm' _ m2, lintegral_withDensity_eq_lintegral_mul _ mj m2.lintegral_prod_left',
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun b => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, Pi.mul_apply, ENNReal.coe_mul,
    ← ENNReal.ofReal_coe_nnreal (p := jac b)]
  simp only [sw, Matrix.one_mul, jac, NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]; rfl
theorem gauss_int (lam : Measure 𝕜) [lam.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : 𝕜 => cexp (-δ * (‖t‖ : ℂ) ^ 2)) lam := by
  let v : Measure 𝕜 := (measureSpaceOfInnerProductSpace (E := 𝕜)).volume
  have : v.IsAddHaarMeasure := instIsAddHaarMeasureVolume
  rw [Measure.isAddLeftInvariant_eq_smul lam v]
  refine Integrable.smul_measure_nnreal ?_
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := 𝕜) (b := δ) (by simpa using hδ) 0 0
def gs (δ : ℝ) (x : Mt 𝕜 n) : ℂ := cexp (-δ * qq x)
theorem gs_eq_prod_exp (δ : ℝ) (x : Mt 𝕜 n) : gs δ x = ∏ p : Pos n, cexp (-δ * (‖x p.1 p.2‖ : ℂ) ^ 2) := by
  rw [gs, qq, ← Complex.exp_sum, ← Finset.mul_sum]; push_cast; rfl
theorem norm_gs_eq_exp (δ : ℝ) (x : Mt 𝕜 n) : ‖gs δ x‖ = Real.exp (-δ * qq x) := by rw [gs, norm_exp]; simp
theorem gs_cont (δ : ℝ) : Continuous (gs δ : Mt 𝕜 n → _) := by
  have := continuous_squareArrayFunction (𝕜 := 𝕜) (n := n); unfold gs; fun_prop
theorem integrable_gs_um (lam : Measure 𝕜) [lam.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun b : UpperTriangularIndex n → 𝕜 => gs δ (um b)) (Measure.pi fun _ => lam) := by
  simp only [gs_eq_prod_exp, prod_pos fun _ t => cexp (-δ * (‖t‖ : ℂ) ^ 2)]
  exact (Integrable.fintype_prod (f := fun (_ : UpperTriangularIndex n) (t : 𝕜) => cexp (-δ * (‖t‖ : ℂ) ^ 2))
    fun _ => gauss_int lam hδ).mul_const _
theorem IsSubexponentialIn.bd {f : Mt 𝕜 n → ℂ} (h : IsSubexponentialIn qq f) : ∃ C : ℝ, ∀ x y : Mt 𝕜 n, qq y = qq x → ‖f y * gs π x‖ ≤ C * ‖gs 1 x‖ := by
  obtain ⟨C, c, h⟩ := h 1 one_pos
  refine ⟨C, fun x y e => ?_⟩
  rw [norm_mul, norm_gs_eq_exp, norm_gs_eq_exp]
  refine (mul_le_mul_of_nonneg_right (h y) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, e]
  gcongr
  nlinarith [qq_nonneg x, Real.pi_gt_three]
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def psi (χ : Fin n → 𝕜 → ℂ) (ω : 𝕜 →* ℂ) (a : Fin n) (t : 𝕜) : ℂ :=
  ((‖t‖ ^ (dk 𝕜 * a.val) : ℝ) : ℂ) * (χ a t * (‖t‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)) * ω t
def DetTwistedFunction (F : G 𝕜 n → ℂ) (ω : 𝕜 →* ℂ) (x : Mt 𝕜 n) : ℂ := F (un x) * ω (of x).det
structure Om (χ : Fin n → 𝕜 → ℂ) (ω : 𝕜 →* ℂ) : Prop where
  zero : ω 0 = 0
  ms : Measurable ω
  un : ∀ t, ‖t‖ = 1 → ‖ω t‖ = 1
  sg : ∀ a, IsSubexponentialIn (fun t => ‖t‖ ^ 2) (psi χ ω a)
  pm : ∀ a, Measurable (psi χ ω a)
theorem key {χ : Fin n → 𝕜 → ℂ} {ω : 𝕜 →* ℂ} (h0 : ω 0 = 0) {w : G 𝕜 n → ℂ} (hw : Eqv χ w) (κ k : G 𝕜 n)
    (b : UpperTriangularIndex n → 𝕜) : (jac b : ℂ) * (w (κ * un (sw (κ⁻¹).val k.val (um b))) * ω (of (sw (κ⁻¹).val k.val (um b))).det) =
      w k * ω ((κ⁻¹).val.det * k.val.det) * ∏ a, psi χ ω a (um b a a) := by
  have d : (uM b).det = ∏ a, uM b a a := det_of_upperTriangular (blockTriangular_uM b)
  rw [of_sw_eq_mul_mul, of_um_eq_uM, det_mul, det_mul]
  by_cases z : (uM b).det = 0
  · obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 (d.symm.trans z)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [show um b a a = 0 from ha, psi, h0, mul_zero])]
    simp [z, h0]
  let B := GeneralLinearGroup.mkOfDetNeZero (uM b) z
  have e : un (sw (κ⁻¹).val k.val (um b)) = κ⁻¹ * B * k := un_of_symm_val (κ⁻¹ * B * k)
  rw [e, mul_assoc κ⁻¹, mul_inv_cancel_left, hw B k (blockTriangular_uM b), d]
  simp only [psi, Finset.prod_mul_distrib, map_mul, map_prod, cB, jac, NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm,
    ofReal_prod, ← uM_apply_diag]
  have e1 (a) : B.val a a = uM b a a := rfl
  have e2 (a) : um b a a = uM b a a := rfl
  simp only [e1, e2]; ring
theorem norm_det {k : G 𝕜 n} (h : k ∈ MaximalCompactGL 𝕜 n) : ‖k.val.det‖ = 1 := by
  have := congrArg (fun A => ‖det A‖) (Loc.mem_unitaryMaximalCompact.1 h)
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at this
  nlinarith [norm_nonneg k.val.det]
theorem SG_qq_prod_psi {χ : Fin n → 𝕜 → ℂ} {ω : 𝕜 →* ℂ} (h : Om χ ω) : IsSubexponentialIn qq fun x : Mt 𝕜 n => ∏ a, psi χ ω a (x a a) :=
  IsSubexponentialIn.prod qq_nonneg _ fun a => (h.sg a).comp (fun x : Mt 𝕜 n => x a a) fun x => norm_entry_sq_le_qq x a a
set_option maxHeartbeats 800000 in
theorem unfold (h : IwasawaLebesgueMeasure 𝕜) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (lam : Measure 𝕜) [lam.IsAddHaarMeasure]
    {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (hF : Coef χ F) : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y)
    (A B : Y → G 𝕜 n) (c : Y → ℂ), (∀ y, A y ∈ MaximalCompactGL 𝕜 n ∧ B y ∈ MaximalCompactGL 𝕜 n) ∧ ∀ ω, Om χ ω → ∀ f : Mt 𝕜 n → ℂ, Measurable f →
      IsSubexponentialIn qq f → Integrable (fun x => f x * gs π x * DetTwistedFunction F ω x) μ ∧
      Integrable (fun y => c y * ω ((A y).val.det * (B y).val.det) * ∫ b, f (sw (A y).val (B y).val (um b)) *
        (gs π (um b) * ∏ a, psi χ ω a (um b a a)) ∂Measure.pi fun _ => lam) ν ∧
      ∫ x, f x * gs π x * DetTwistedFunction F ω x ∂μ = ∫ y, c y * ω ((A y).val.det * (B y).val.det) *
        (∫ b, f (sw (A y).val (B y).val (um b)) *
          (gs π (um b) * ∏ a, psi χ ω a (um b a a)) ∂Measure.pi fun _ => lam) ∂ν := by
  obtain ⟨Y, _, _, _, _, _, m, κ, w, _, cκ, hκ, cw, hw, hF⟩ := hF
  set β : Measure (UpperTriangularIndex n → 𝕜) := Measure.pi fun _ => lam
  obtain ⟨c, -, mp⟩ := measurePreserving_iwasawa h μ β
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  refine ⟨Y × MaximalCompactGL 𝕜 n, inferInstance, m.prod (hm _), fun y => (κ y.1)⁻¹, fun y => y.2, fun y => c * w y.1 y.2,
    fun y => ⟨inv_mem (hκ _), y.2.2⟩, fun ω hω f mf sf => ?_⟩
  have cκ' : Continuous fun y => ((κ y)⁻¹).val := Units.continuous_val.comp cκ.inv
  let g : Y → MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) → Mt 𝕜 n := fun y p => sw ((κ y)⁻¹).val p.1.1.val (um p.2)
  have mg : Measurable (Function.uncurry g) := (continuous_sw₃.comp (((cκ'.comp continuous_fst).prodMk
    (val_cont.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_um₂.comp (continuous_snd.comp continuous_snd)))).measurable
  have mp2 := ((MeasurePreserving.id m).skew_product mg (μd := μ)
    (μc := (hm _).prod (β.withDensity fun b => (c * jac b : ℝ≥0))) (.of_forall fun y => by
    have e : g y = sw ((κ y)⁻¹).val 1 ∘ fun p => sw 1 p.1.1.val (um p.2) := by
      ext1 p; exact of.injective (by simp [g, of_sw_eq_mul_mul, Matrix.mul_assoc])
    have ms : Measurable (sw ((κ y)⁻¹).val 1 : Mt 𝕜 n → _) :=
      (continuous_sw₃.comp ((continuous_const (y := (((κ y)⁻¹).val, 1))).prodMk continuous_id)).measurable
    rw [e, ← Measure.map_map ms mp.1, mp.2, mp_left μ (inv_mem (hκ y))])).comp (measurePreserving_prodAssoc _ _ _)
  let Th : Y × Mt 𝕜 n → ℂ := fun p => f p.2 * gs π p.2 * (w p.1 (κ p.1 * un p.2) * ω (of p.2).det)
  have mT : Measurable Th := ((mf.comp measurable_snd).mul ((gs_cont π).measurable.comp measurable_snd)).mul
    (((cw.comp (continuous_fst.prodMk ((cκ.comp continuous_fst).mul continuous_snd))).measurable.comp
      (measurable_fst.prodMk (measurable_un.comp measurable_snd))).mul
        (hω.ms.comp (det_cont.measurable.comp measurable_snd)))
  have mj : Measurable fun b : UpperTriangularIndex n → 𝕜 => (c * jac b : ℝ≥0) := jac_meas.const_mul c
  have mj2 : Measurable fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => (c * jac p.2 : ℝ≥0) := mj.comp measurable_snd
  rw [prod_withDensity_right mj.coe_nnreal_ennreal] at mp2
  let T : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) → Y × Mt 𝕜 n := fun p => (p.1.1, g p.1.1 (p.1.2, p.2))
  have mp3 : MeasurePreserving T _ _ := mp2
  let Ξ : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) → ℂ := fun p => c * w p.1.1 p.1.2 * ω (((κ p.1.1)⁻¹).val.det * p.1.2.1.val.det) *
    (f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * (gs π (um p.2) * ∏ a, psi χ ω a (um p.2 a a)))
  have qs (p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜)) : qq (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) = qq (um p.2) :=
    qq_sw_of_unitary (Loc.mem_unitaryMaximalCompact.1 (inv_mem (hκ _))) (Loc.mem_unitaryMaximalCompact.1 p.1.2.2) _
  have eΞ (p) : (c * jac p.2 : ℝ≥0) • Th (T p) = Ξ p := by
    have := key hω.zero (hw p.1.1) (κ p.1.1) p.1.2 p.2
    simp only [Th, T, g, Ξ, NNReal.smul_def, real_smul, NNReal.coe_mul, ofReal_mul, gs, qs]
    linear_combination (c * f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * cexp (-π * qq (um p.2))) * this
  have iΞ : Integrable Ξ ((m.prod (hm _)).prod β) := by
    obtain ⟨C, hC⟩ := (isCompact_range (cw.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd (X := Y) (Y := MaximalCompactGL 𝕜 n)))))).isBounded.exists_norm_le
    have s1 : IsSubexponentialIn (fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) fun p =>
        f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * ∏ a, psi χ ω a (um p.2 a a) := by
      have a1 := sf.comp (q' := fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) _ fun p => (qs p).le
      have a2 := (SG_qq_prod_psi hω).comp (q' := fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) _ fun p => le_rfl
      exact a1.mul a2
    obtain ⟨D, d, hD⟩ := s1 1 one_pos
    refine Integrable.mono' (((integrable_gs_um lam one_pos).norm.const_mul (c * C * D)).comp_snd _) ?_ (.of_forall fun p => ?_)
    · rw [← funext eΞ]
      exact ((mj.comp measurable_snd).smul (mT.comp mp3.1)).aestronglyMeasurable
    · have h1 : ‖w p.1.1 p.1.2‖ ≤ C := hC _ ⟨p.1, rfl⟩
      have h2 := hω.un (((κ p.1.1)⁻¹).val.det * p.1.2.1.val.det) (by
        rw [norm_mul, norm_det (inv_mem (hκ _)), norm_det p.1.2.2, one_mul])
      have h3 : Real.exp (1 * qq (um p.2)) * ‖gs π (um p.2)‖ ≤ ‖gs 1 (um p.2)‖ := by
        rw [norm_gs_eq_exp, norm_gs_eq_exp, ← Real.exp_add]; gcongr; nlinarith [qq_nonneg (um p.2), Real.pi_gt_three]
      have C0 := (norm_nonneg _).trans h1
      simp only [Ξ, Function.comp]
      rw [mul_comm (gs _ _), ← mul_assoc (f _), norm_mul, norm_mul, norm_mul, norm_mul _ (gs _ _), h2, mul_one,
        mul_assoc _ D, norm_real, NNReal.norm_eq]
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 c.2) ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (hD p) (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 d)
  have iT : Integrable Th (m.prod μ) := by
    rw [← mp3.integrable_comp mT.aestronglyMeasurable, integrable_withDensity_iff_integrable_smul mj2]
    exact iΞ.congr (.of_forall fun p => (eΞ p).symm)
  have e1 (x) : ∫ y, Th (y, x) ∂m = f x * gs π x * DetTwistedFunction F ω x := by
    simp only [Th, integral_const_mul, integral_mul_const, DetTwistedFunction, hF]
  refine ⟨by simpa only [e1] using iT.integral_prod_right, by
    simpa only [Ξ, integral_const_mul] using iΞ.integral_prod_left, ?_⟩
  simp only [← e1]
  rw [← integral_prod_symm _ iT, ← mp3.2, integral_map mp3.1.aemeasurable mT.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul mj2]
  simp only [Function.comp, eΞ]
  rw [integral_prod _ iΞ]
  simp only [Ξ, integral_const_mul]
theorem coef_cont {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (hF : Coef χ F) : Continuous F := by
  obtain ⟨Y, _, _, _, _, _, m, κ, w, _, cκ, hκ, cw, hw, hF⟩ := hF
  have : LocallyCompactSpace (G 𝕜 n) := inferInstance
  have := continuous_parametric_integral_of_continuous (μ := m) (f := fun g y => w y (κ y * g))
    (cw.comp (continuous_snd.prodMk ((cκ.comp continuous_snd).mul continuous_fst))) isCompact_univ
  simpa only [Measure.restrict_univ, ← hF] using this
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open Matrix MeasureTheory Complex MvPolynomial
open scoped Real NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → 𝕜 →+* ℂ}
def ev (τ : ι → 𝕜 →+* ℂ) (x : Mt 𝕜 n) : PP ι n →ₐ[ℂ] ℂ := aeval fun v => τ v.1 (x v.2.1 v.2.2)
theorem ev_RS_eq_ev_sw (A B : Matrix (Fin n) (Fin n) 𝕜) (x : Mt 𝕜 n) (P : PP ι n) :
    ev τ x (RS (fun i => A.map (τ i)) (fun i => B.map (τ i)) P) = ev τ (sw A B x) P := by
  have : (ev τ x).comp (RS (fun i => A.map (τ i)) (fun i => B.map (τ i))) = ev τ (sw A B x) := by
    ext ⟨i, a, b⟩
    simp only [ev, RS, AlgHom.comp_apply, aeval_X, map_sum, map_smul, sw, of_symm_apply, mul_apply, map_mul, map_apply,
      of_apply, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact DFunLike.congr_fun this P
theorem continuous_ev_and_SG (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) (P : PP ι n) :
    Continuous (fun x => ev τ x P) ∧ IsSubexponentialIn qq fun x : Mt 𝕜 n => ev τ x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [ev] using ⟨continuous_const, IsSubexponentialIn.const qq_nonneg a⟩
  | add p q a b => simpa only [map_add] using ⟨a.1.add b.1, a.2.add b.2⟩
  | mul_X p q a =>
    have c := (AddMonoidHomClass.isometry_of_norm (τ q.1) (hτ q.1)).continuous
    simp only [map_mul, ev, aeval_X]
    exact ⟨a.1.mul (by fun_prop), a.2.mul ((IsSubexponentialIn.pw (τ q.1) zero_le_one fun t => by simp [hτ]).comp
      (fun x : Mt 𝕜 n => x q.2.1 q.2.2) fun x => norm_entry_sq_le_qq x _ _)⟩
def MM (lam : Measure 𝕜) (τ : ι → 𝕜 →+* ℂ) (ψ : Fin n → 𝕜 → ℂ) (p : Pos n) : (ι → ℕ) → ℂ :=
  if p.1 ≤ p.2 then gaussianMoment lam τ (if p.1 = p.2 then ψ p.1 else 1) else fun m => ∏ i, 0 ^ m i
theorem int_ell (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) (lam : Measure 𝕜) [lam.IsAddHaarMeasure] {χ : Fin n → 𝕜 → ℂ} {ω : 𝕜 →* ℂ}
    (h : Om χ ω) (Q : PP ι n) : ∫ b, ev τ (um b) Q * (gs π (um b) * ∏ a, psi χ ω a (um b a a)) ∂(Measure.pi fun _ => lam) =
      ell (MM lam τ (psi χ ω)) Q := by
  have I (Q : PP ι n) : Integrable (fun b => ev τ (um b) Q * (gs π (um b) * ∏ a, psi χ ω a (um b a a)))
      (Measure.pi fun _ => lam) := by
    obtain ⟨C, hC⟩ := ((continuous_ev_and_SG hτ Q).2.mul (SG_qq_prod_psi h)).bd
    refine ((integrable_gs_um lam one_pos).norm.const_mul C).mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun b => ?_)
    · exact ((continuous_ev_and_SG hτ Q).1.comp continuous_um₂).measurable.mul (((gs_cont _).comp continuous_um₂).measurable.mul
        (Finset.measurable_prod _ fun a _ => (h.pm a).comp
          (((continuous_apply a).comp (continuous_apply a)).comp continuous_um₂).measurable))
    · rw [mul_comm (gs _ _), ← mul_assoc]; exact hC _ _ rfl
  induction Q using MvPolynomial.induction_on' with
  | add p q a b => simp only [map_add, add_mul]; rw [integral_add (I p) (I q), a, b]
  | monomial m a =>
    let g : Pos n → 𝕜 → ℂ := fun p t => (∏ i, τ i t ^ m (i, p)) * (cexp (-π * (‖t‖ : ℂ) ^ 2) *
      (if p.1 = p.2 then psi χ ω p.1 else 1) t)
    have e (x : Mt 𝕜 n) : ev τ x (monomial m a) * (gs π x * ∏ a, psi χ ω a (x a a)) = a * ∏ p, g p (x p.1 p.2) := by
      simp only [g, Finset.prod_mul_distrib, ← gs_eq_prod_exp, ev, aeval_monomial, ← mul_assoc]
      congr 1
      · rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Finset.prod_comm]; rfl
      · rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun a _ => by simp [ite_apply]
    simp only [e, prod_pos, integral_const_mul, integral_mul_const, ell_mon]
    rw [integral_fintype_prod_eq_prod fun (p : UpperTriangularIndex n) t => g p.1 t,
      ← Fintype.prod_subtype_mul_prod_subtype fun p : Pos n => p.1 ≤ p.2]
    congr 2
    · exact Finset.prod_congr rfl fun p _ => by rw [MM, if_pos p.2]; rfl
    · refine Finset.prod_congr rfl fun p _ => ?_
      have : p.1.1 ≠ p.1.2 := fun e => p.2 e.le
      rw [MM, if_neg p.2]; simp [g, this]
def GaussianPolynomialIntegral (μ : Measure (Mt 𝕜 n)) (τ : ι → 𝕜 →+* ℂ) (F : G 𝕜 n → ℂ) (ω : 𝕜 →* ℂ) (P : PP ι n) : ℂ :=
  ∫ x, ev τ x P * gs π x * DetTwistedFunction F ω x ∂μ
variable (h : IwasawaLebesgueMeasure 𝕜) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (lam : Measure 𝕜) [lam.IsAddHaarMeasure]
  {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (hF : Coef χ F) (hτ : ∀ i t, ‖τ i t‖ = ‖t‖)
include h hF hτ
theorem eq_integral_ell_MM_RS : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y)
    (A B : Y → G 𝕜 n) (c : Y → ℂ), (∀ y, A y ∈ MaximalCompactGL 𝕜 n ∧ B y ∈ MaximalCompactGL 𝕜 n) ∧ ∀ ω, Om χ ω → ∀ P : PP ι n,
      Integrable (fun y => c y * ω ((A y).val.det * (B y).val.det) * ell (MM lam τ (psi χ ω))
        (RS (fun i => (A y).val.map (τ i)) (fun i => (B y).val.map (τ i)) P)) ν ∧
      GaussianPolynomialIntegral μ τ F ω P = ∫ y, c y * ω ((A y).val.det * (B y).val.det) * ell (MM lam τ (psi χ ω))
        (RS (fun i => (A y).val.map (τ i)) (fun i => (B y).val.map (τ i)) P) ∂ν := by
  obtain ⟨Y, _, ν, A, B, c, k, H⟩ := unfold h μ lam hF
  refine ⟨Y, _, ν, A, B, c, k, fun ω hω P => ?_⟩
  simpa only [GaussianPolynomialIntegral, ← ev_RS_eq_ev_sw, int_ell hτ lam hω] using (H ω hω _ (continuous_ev_and_SG hτ P).1.measurable (continuous_ev_and_SG hτ P).2).2
theorem nonvan (F0 : F ≠ 0) {ω : 𝕜 →* ℂ} (hω : Om χ ω) (cω : ContinuousOn ω {t | t ≠ 0})
    (sp : ∀ l : 𝕜 →L[ℝ] ℝ, ∃ c : ι → ℂ, ∀ t, (l t : ℂ) = ∑ i, c i * τ i t) : ∃ P, GaussianPolynomialIntegral μ τ F ω P ≠ 0 := by
  by_contra k
  push Not at k
  obtain ⟨Y, _, ν, A, B, c, -, H⟩ := unfold h μ (Measure.addHaar (G := 𝕜)) hF
  obtain ⟨g, hg⟩ := Function.ne_iff.1 F0
  have d : (of (of.symm g.val)).det ≠ 0 := g.det_ne_zero
  have := eq_zero_of_moments_eq_zero μ (fun x => gs π x * DetTwistedFunction F ω x)
    (by simpa using (H ω hω (fun _ => 1) measurable_const (IsSubexponentialIn.const qq_nonneg 1)).1) (fun l => ?_) (fun l m => ?_)
    (v := of.symm g.val) ((gs_cont _).continuousAt.mul (((coef_cont hF).continuousAt.comp
      (continuousOn_un.continuousAt (det_open.mem_nhds d))).mul ((cω.continuousAt (isOpen_ne.mem_nhds d)).comp
        det_cont.continuousAt)))
  · have e := (map_mul ω _ _).symm.trans ((congrArg ω (mul_inv_cancel₀ d)).trans (map_one ω))
    simp only [DetTwistedFunction, un_of_symm_val, gs, mul_eq_zero, Complex.exp_ne_zero, false_or] at this
    rcases this with a | a
    · exact hg a
    · rw [a, zero_mul] at e; exact zero_ne_one e
  · have := (H ω hω (fun x => (Real.exp |l x| : ℝ)) (Continuous.measurable (by fun_prop))
      ((IsSubexponentialIn.exp (fun x => ‖x‖) norm_sq_le_qq ‖l‖).mono fun x => by
        simp only [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact l.le_opNorm x)).1.norm
    simpa only [mul_assoc, norm_mul (Real.exp _ : ℂ), norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using this
  · choose c hc using fun p : Pos n => sp (l.comp ((ContinuousLinearMap.single ℝ (fun _ => Fin n → 𝕜) p.1).comp
      (ContinuousLinearMap.single ℝ (fun _ => 𝕜) p.2)))
    rw [← k ((∑ p : Pos n, ∑ i, c p i • X (i, p)) ^ m), GaussianPolynomialIntegral]
    congr 1; ext x
    rw [mul_assoc, map_pow]
    congr 2
    simp only [map_sum, map_smul, ev, aeval_X, smul_eq_mul, ← hc, ← ofReal_sum, ContinuousLinearMap.comp_apply]
    rw [← map_sum, Fintype.sum_prod_type]
    simp only [← map_sum]
    simp [Finset.univ_sum_single]
omit h hF hτ in
def detDifferentialOperator (n : ℕ) (i j : ι) (c : ℂ) : Module.End ℂ (PP ι n) := (ex_phi (DD i j c) (DD_mul_comm i j c)).choose (GenericPolynomialMatrix n).det
theorem zeta_b (i j : ι) (c0 : ℂ) (hj : ∀ t, τ j t = τ i (star t)) {ω : 𝕜 →* ℂ} (h1 : Om χ ω)
    (h2 : Om χ (ω * (τ i).toMonoidHom)) (h3 : MomentShiftOperator i j c0 (gaussianMoment lam τ 1) = 0) (lb : Fin n → ℂ)
    (h4 : ∀ a m, MomentShiftOperator i j c0 (gaussianMoment lam τ (psi χ (ω * (τ i).toMonoidHom) a)) m = lb a * gaussianMoment lam τ (psi χ ω a) m)
    (P : PP ι n) : GaussianPolynomialIntegral μ τ F (ω * (τ i).toMonoidHom) (detDifferentialOperator n i j c0 P) = (∏ a, lb a) * GaussianPolynomialIntegral μ τ F ω P := by
  obtain ⟨Y, _, ν, A, B, c, k, H⟩ := eq_integral_ell_MM_RS h μ lam hF hτ
  rw [(H _ h1 _).2, (H _ h2 _).2, ← integral_const_mul]
  congr 1; ext y
  have hφ := (ex_phi (DD (n := n) i j c0) (DD_mul_comm i j c0)).choose_spec
  have e (C : Matrix (Fin n) (Fin n) 𝕜) : C.map (τ j) = (Cᴴᵀ).map (τ i) := by ext a b; simp [hj]
  have := LinearMap.congr_fun (det_cov (ex_phi (DD (n := n) i j c0) (DD_mul_comm i j c0)).choose
    (RS (fun i => (A y).val.map (τ i)) (fun i => (B y).val.map (τ i))).toLinearMap
    ((A y).val.map (τ i)) ((B y).val.map (τ i)) fun a b => by
      simp only [hφ]
      refine DD_mul_RS _ _ i j c0 ?_ ?_ a b
      · rw [e, ← transpose_map, ← Matrix.map_mul, ← transpose_mul, Loc.mem_unitaryMaximalCompact.1 (k y).1]; simp
      · rw [e, ← transpose_map, ← Matrix.map_mul, ← transpose_mul, mul_eq_one_comm.1 (Loc.mem_unitaryMaximalCompact.1 (k y).2)]; simp) P
  simp only [Module.End.mul_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply] at this
  have e2 := ell_det i j c0 _ hφ (MM lam τ (psi χ (ω * (τ i).toMonoidHom))) (MM lam τ (psi χ ω)) lb
    (fun a b hab => by simp [MM, hab.le, hab.ne, h3]) (fun a m => by simpa [MM] using h4 a m)
    (fun a b hab => by simp [MM, hab]) (RS (fun i => (A y).val.map (τ i)) (fun i => (B y).val.map (τ i)) P)
  rw [this, map_smul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
    ← map_mul, smul_eq_mul] at e2
  rw [MonoidHom.mul_apply, detDifferentialOperator]
  linear_combination c y * ω ((A y).val.det * (B y).val.det) * e2
theorem zeta_a (ω : ℕ → 𝕜 →* ℂ) (N : ℕ) (h1 : ∀ s, N ≤ s → Om χ (ω s)) (h2 : ∀ s t, ‖t‖ = 1 → ω s t = 1)
    (Γ : Fin n → ℕ → ℂ) (h3 : ∀ a s, N ≤ s → Γ a s ≠ 0)
    (h4 : ∀ a m, ∃ q : Polynomial ℂ, ∀ s, N ≤ s → gaussianMoment lam τ (psi χ (ω s) a) m = q.eval (s : ℂ) * Γ a s) (P : PP ι n) :
    ∃ p : Polynomial ℂ, ∀ s, N ≤ s → GaussianPolynomialIntegral μ τ F (ω s) P = p.eval (s : ℂ) * ∏ a, Γ a s := by
  obtain ⟨Y, _, ν, A, B, c, k, H⟩ := eq_integral_ell_MM_RS h μ lam hF hτ
  choose q hq using h4
  let T : PP ι n →ₗ[ℂ] Polynomial ℂ := (basisMonomials (ι × Pos n) ℂ).constr ℂ fun m => ∏ p : Pos n,
    if p.1 = p.2 then q p.1 fun i => m (i, p) else Polynomial.C (MM lam τ (fun _ => 1) p fun i => m (i, p))
  have e (s) (hs : N ≤ s) (Q) : ell (MM lam τ (psi χ (ω s))) Q = (T Q).eval (s : ℂ) * ∏ a, Γ a s := by
    induction Q using MvPolynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, Polynomial.eval_add, add_mul]
    | monomial m a =>
      have : (monomial m a : PP ι n) = a • basisMonomials (ι × Pos n) ℂ m := by simp [smul_monomial]
      rw [ell_mon, this, map_smul, Module.Basis.constr_basis, Polynomial.eval_smul, smul_eq_mul, mul_assoc,
        Polynomial.eval_prod, Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        mul_right_comm]
      congr 1
      · simp [MM, hq _ _ s hs]
      · refine Finset.prod_congr rfl fun b hb => ?_
        have := (Finset.ne_of_mem_erase hb).symm
        simp [MM, this]
  obtain ⟨W, fg, hW⟩ := ex_W P
  have o (s y) : ω s ((A y).val.det * (B y).val.det) = 1 :=
    h2 _ _ (by rw [norm_mul, norm_det (k y).1, norm_det (k y).2, one_mul])
  obtain ⟨p, hp⟩ := int_poly ν (W.map T) (fg.map T) _ (fun y => Submodule.mem_map_of_mem
    (hW (fun i => (A y).val.map (τ i)) (fun i => (B y).val.map (τ i)))) c N fun s hs => by
      have := (H _ (h1 s hs) P).1.mul_const (∏ a, Γ a s)⁻¹
      simpa only [o, e s hs, mul_one, mul_assoc,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun a _ => h3 a s hs)] using this
  refine ⟨p, fun s hs => ?_⟩
  rw [(H _ (h1 s hs) P).2, ← hp, ← integral_mul_const]
  simp only [o, e s hs, mul_one, mul_assoc]
end LocalHarmonicAnalysis.Lr.Z
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.Z
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {n : ℕ}
theorem measurable_of_eq_off_zero {𝕜 : Type} [RCLike 𝕜] {f g : 𝕜 → ℂ} (hf : Measurable f) (h : ∀ t, t ≠ 0 → g t = f t) : Measurable g :=
  hf.measurable_of_countable_ne ((Set.countable_singleton 0).mono fun t ht => by_contra fun k => ht (h t k).symm)
theorem measurable_chC₂ (k v) : Measurable (chC k v) := by unfold chC; fun_prop
theorem chC_norm (k v) {t : ℂ} (h : t ≠ 0) : ‖chC k v t‖ = ‖t‖ ^ (2 * v.re) := by
  rw [chC, norm_mul, norm_zpow, norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 h)]; simp [h]
theorem measurable_chR (e v) : Measurable (chR e v) := by
  rw [funext (Loc.realChar_eq_complexChar e v)]; exact (measurable_chC₂ _ _).comp measurable_ofReal
theorem norm_chR (e v) {t : ℝ} (h : t ≠ 0) : ‖chR e v t‖ = ‖t‖ ^ v.re := by
  rw [Loc.realChar_eq_complexChar, chC_norm _ _ (ofReal_ne_zero.2 h)]; simp; congr 1; ring
theorem psi_chC_eq (k : Fin n → ℤ) (u : Fin n → ℂ) {ω : ℂ →* ℂ} {k' v} (h : ∀ t, t ≠ 0 → ω t = chC k' v t) (a t) (ht : t ≠ 0) :
    psi (fun i => chC (k i) (u i)) ω a t = chC (k a + k') (u a + (n - 1) / 2 + v) t := by
  have r0 : (‖t‖ : ℂ) ≠ 0 := by simpa using ht
  rw [psi, h t ht, ← Loc.chC_mul _ _ _ _ ht, dk, finrank_real_complex, chC, chC, chC, rhoB, ofReal_pow, ← cpow_natCast,
    show 2 * (u a + (n - 1) / 2) = (2 * a.val : ℕ) + (2 * u a + (2 : ℕ) * ((n - 1) / 2 - a)) by push_cast; ring,
    cpow_add _ _ r0, cpow_add _ _ r0]; ring
theorem psi_chR_eq (e : Fin n → ℕ) (u : Fin n → ℂ) {ω : ℝ →* ℂ} {e' v} (h : ∀ t, t ≠ 0 → ω t = chR e' v t) (a t) (ht : t ≠ 0) :
    psi (fun i => chR (e i) (u i)) ω a t = chR (e a + e') (u a + (n - 1) / 2 + v) t := by
  have r0 : (|t| : ℝ) ≠ (0 : ℂ) := by simpa using ht
  rw [psi, h t ht, ← Loc.chR_mul _ _ _ _ ht, dk, Module.finrank_self, chR, chR, chR, rhoB, ofReal_pow, ← cpow_natCast,
    show (u a + (n - 1) / 2) = (1 * a.val : ℕ) + (u a + (1 : ℕ) * ((n - 1) / 2 - a)) by push_cast; ring,
    cpow_add _ _ r0, cpow_add _ _ r0, Real.norm_eq_abs]; ring
theorem isTwistingCharacter_of_norm_eq_rpow {𝕜 : Type} [RCLike 𝕜] {χ : Fin n → 𝕜 → ℂ} {ω : 𝕜 →* ℂ} (h0 : ω 0 = 0) {f : 𝕜 → ℂ} {g : Fin n → 𝕜 → ℂ}
    (mf : Measurable f) (mg : ∀ a, Measurable (g a)) (hf : ∀ t, t ≠ 0 → ω t = f t)
    (hg : ∀ a t, t ≠ 0 → psi χ ω a t = g a t) {r : ℝ} (nf : ∀ t, t ≠ 0 → ‖f t‖ = ‖t‖ ^ r) {ρ : Fin n → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (ng : ∀ a t, t ≠ 0 → ‖g a t‖ = ‖t‖ ^ ρ a) : Om χ ω :=
  ⟨h0, measurable_of_eq_off_zero mf hf, fun t ht => by
    have : t ≠ 0 := by rintro rfl; simp at ht
    rw [hf t this, nf t this, ht, Real.one_rpow], fun a => IsSubexponentialIn.pw _ (hρ a) fun t => by
      by_cases z : t = 0
      · rw [z, psi, h0, mul_zero, norm_zero]; positivity
      · rw [hg a t z, ng a t z], fun a => measurable_of_eq_off_zero (mg a) (hg a)⟩
theorem omC (k : Fin n → ℤ) (u : Fin n → ℂ) {ω : ℂ →* ℂ} {k' v} (h0 : ω 0 = 0) (h : ∀ t, t ≠ 0 → ω t = chC k' v t)
    (hv : ∀ a, 0 ≤ (u a + (n - 1) / 2 + v).re) : Om (fun i => chC (k i) (u i)) ω :=
  isTwistingCharacter_of_norm_eq_rpow h0 (measurable_chC₂ _ _) (fun _ => measurable_chC₂ _ _) h (psi_chC_eq k u h) (fun _ => chC_norm _ _)
    (fun a => mul_nonneg zero_le_two (hv a)) fun _ _ => chC_norm _ _
theorem omR (e : Fin n → ℕ) (u : Fin n → ℂ) {ω : ℝ →* ℂ} {e' v} (h0 : ω 0 = 0) (h : ∀ t, t ≠ 0 → ω t = chR e' v t)
    (hv : ∀ a, 0 ≤ (u a + (n - 1) / 2 + v).re) : Om (fun i => chR (e i) (u i)) ω :=
  isTwistingCharacter_of_norm_eq_rpow h0 (measurable_chR _ _) (fun _ => measurable_chR _ _) h (psi_chR_eq e u h) (fun _ => norm_chR _ _) hv fun _ _ => norm_chR _ _
theorem ex_N (u u' : Fin n → ℂ) : ∃ N : ℕ, ∀ s : ℕ, N ≤ s → (s : ℂ) ≠ 0 ∧ (∀ a, 0 ≤ (u a + (n - 1) / 2 + s).re) ∧
    ∀ a, 0 ≤ (u' a + (n - 1) / 2 + s).re := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖fun a => u a + (n - 1) / 2‖ + ‖fun a => u' a + (n - 1) / 2‖)
  have k (f : Fin n → ℂ) (a) (s : ℕ) (h : ‖f‖ ≤ s) : 0 ≤ (f a + s).re := by
    have := (abs_re_le_norm (f a)).trans (norm_le_pi_norm f a)
    rw [add_re, natCast_re]; linarith [neg_abs_le (f a).re]
  refine ⟨N + 1, fun s hs => ?_⟩
  have : (N : ℝ) ≤ s := by exact_mod_cast (by omega : N ≤ s)
  exact ⟨Nat.cast_ne_zero.2 (by omega), fun a => k (fun a => u a + (n - 1) / 2) a s
    (by linarith [norm_nonneg fun a => u' a + (n - 1) / 2]),
    fun a => k (fun a => u' a + (n - 1) / 2) a s (by linarith [norm_nonneg fun a => u a + (n - 1) / 2])⟩
theorem τR_norm (i t) : ‖τR i t‖ = ‖t‖ := by simp [τR]
theorem τC_norm (i t) : ‖τC i t‖ = ‖t‖ := by cases i <;> simp [τC]
theorem bC (h : IwasawaLebesgueMeasure ℂ) (μ : Measure (Mt ℂ n)) [μ.IsAddHaarMeasure] {k : Fin n → ℤ} {u : Fin n → ℂ} {F : G ℂ n → ℂ}
    (hF : Coef (fun i => chC (k i) (u i)) F) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ a, 0 ≤ (u a + (n - 1) / 2 + s).re) (P) :
    GaussianPolynomialIntegral μ τC F (Loc.complexCharHom 0 s * (τC true).toMonoidHom) (detDifferentialOperator n true false π P) =
      (∏ a, -(u a + k a / 2 + ((n - 1) / 2 + 1) + s)) * GaussianPolynomialIntegral μ τC F (Loc.complexCharHom 0 s) P := by
  have z : Loc.complexCharHom 0 s 0 = 0 := by simp [Loc.complexCharHom, chC, s0]
  have e (t : ℂ) (ht : t ≠ 0) : (Loc.complexCharHom 0 s * (τC true).toMonoidHom) t = chC 1 (s + 1 / 2) t := by
    have := chC_pow 1 0 ht
    simp only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero] at this
    rw [← zero_add (1 : ℤ), ← Loc.chC_mul _ _ _ _ ht, ← this]; rfl
  have hs' (a) : 0 ≤ (u a + (n - 1) / 2 + (s + 1 / 2)).re := by
    rw [← add_assoc, add_re]; exact add_nonneg (hs a) (by norm_num)
  refine zeta_b h μ volume hF τC_norm true false π (fun t => rfl) (omC k u z (fun _ _ => rfl) hs)
    (omC k u (by simp [z]) e hs') (funext fun m => ?_) _ (fun a m => ?_) P
  · rw [DsC 0 (v := 0) le_rfl _ fun t _ => by simp [chC]]; simp
  · rw [DsC _ (hs' a) _ (psi_chC_eq k u e a), gaussian_moment_complex _ (hs a) _ (psi_chC_eq k u (fun _ _ => rfl) a)]
    congr 1
    · push_cast; ring
    · refine if_congr (by omega) ?_ rfl
      congr 2; ring
theorem realCharHom_zero_apply_zero {s : ℂ} (s0 : s ≠ 0) : Loc.realCharHom 0 s 0 = 0 := by simp [Loc.realCharHom_apply, chR, s0]
theorem bR (h : IwasawaLebesgueMeasure ℝ) (μ : Measure (Mt ℝ n)) [μ.IsAddHaarMeasure] {e : Fin n → ℕ} {u : Fin n → ℂ} {F : G ℝ n → ℂ}
    (hF : Coef (fun i => chR (e i) (u i)) F) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ a, 0 ≤ (u a + (n - 1) / 2 + s).re) (P) :
    GaussianPolynomialIntegral μ τR F (Loc.realCharHom 0 s * (τR ()).toMonoidHom) (detDifferentialOperator n () () (2 * π) P) =
      (∏ a, -(u a + ((n - 1) / 2 + 1) + s)) * GaussianPolynomialIntegral μ τR F (Loc.realCharHom 0 s) P := by
  have z := realCharHom_zero_apply_zero s0
  have e1 (t : ℝ) (ht : t ≠ 0) : (Loc.realCharHom 0 s * (τR ()).toMonoidHom) t = chR 1 (s + 1) t := by
    have := pow_eq_chR 1 ht
    simp only [pow_one, Nat.cast_one] at this
    rw [← zero_add (1 : ℕ), ← Loc.chR_mul _ _ _ _ ht, ← this, ← Loc.realCharHom_apply]; rfl
  have hs' (a) : 0 ≤ (u a + (n - 1) / 2 + (s + 1)).re := by
    rw [← add_assoc, add_re]; exact add_nonneg (hs a) (by norm_num)
  refine zeta_b h μ volume hF τR_norm () () (2 * π) (fun t => rfl) (omR e u z (fun _ _ => Loc.realCharHom_apply _ _ _) hs)
    (omR e u (by simp [z]) e1 hs') (funext fun m => ?_) _ (fun a m => ?_) P
  · rw [DsR 0 (v := 0) le_rfl _ (fun t _ => by simp [chR]) _ (by simp)]; simp
  · rw [DsR _ (hs' a) _ (psi_chR_eq e u e1 a), gaussian_moment_real _ (hs a) _ (psi_chR_eq e u (fun _ _ => Loc.realCharHom_apply _ _ _) a)]
    · congr 1
      · ring
      · refine if_congr (by grind) ?_ rfl
        congr 1; ring
    · intro _ k
      have := hs a
      have k := congrArg re k
      rw [← add_assoc, add_re, one_re, zero_re] at k
      linarith
theorem G_poly (j : ℕ) (x : ℂ) : ∃ q : Polynomial ℂ, ∀ s : ℂ, 0 < (s + x).re →
    Gammaℝ (s + x + 2 * j) = q.eval s * Gammaℝ (s + x) := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j k =>
    obtain ⟨q, k⟩ := k
    refine ⟨q * (Polynomial.X + .C (x + 2 * j)) * .C (2 * π : ℂ)⁻¹, fun s hs => ?_⟩
    rw [show s + x + 2 * (j + 1 : ℕ) = s + x + 2 * j + 2 by push_cast; ring, Gammaℝ_add_two, k s hs]
    · simp; ring
    · intro z
      have := congrArg re z
      rw [add_re] at this; simp at this hs; linarith [Nat.cast_nonneg (α := ℝ) j]
theorem aR (h : IwasawaLebesgueMeasure ℝ) (μ : Measure (Mt ℝ n)) [μ.IsAddHaarMeasure] {e : Fin n → ℕ} {u : Fin n → ℂ} {F : G ℝ n → ℂ}
    (hF : Coef (fun i => chR (e i) (u i)) F) {N : ℕ}
    (hs : ∀ s : ℕ, N ≤ s → (s : ℂ) ≠ 0 ∧ ∀ a, 0 ≤ (u a + (n - 1) / 2 + s).re) (P) :
    (∀ a (s : ℕ), N ≤ s → 0 < (s + (u a + (e a % 2 : ℕ) + ((n - 1) / 2 + 1)) : ℂ).re) ∧
    ∃ p : Polynomial ℂ, ∀ s : ℕ, N ≤ s → GaussianPolynomialIntegral μ τR F (Loc.realCharHom 0 s) P =
      p.eval (s : ℂ) * ∏ a, Gammaℝ (s + (u a + (e a % 2 : ℕ) + ((n - 1) / 2 + 1))) := by
  have p (a) (s : ℕ) (k : N ≤ s) : 0 < (s + (u a + (e a % 2 : ℕ) + ((n - 1) / 2 + 1)) : ℂ).re := by
    have := (hs s k).2 a
    simp only [add_re, natCast_re, one_re] at *
    linarith [Nat.cast_nonneg (α := ℝ) (e a % 2)]
  refine ⟨p, zeta_a h μ volume hF τR_norm (fun s => Loc.realCharHom 0 s) N (fun s k => omR e u (realCharHom_zero_apply_zero (hs s k).1)
    (fun _ _ => Loc.realCharHom_apply _ _ _) (hs s k).2) (fun s t ht => ?_) _
    (fun a s k => Gammaℝ_ne_zero_of_re_pos (p a s k)) (fun a m => ?_) P⟩
  · rw [Loc.realCharHom_apply, chR, ← Real.norm_eq_abs, ht]; simp
  by_cases c : Even (m () + (e a + 0))
  · obtain ⟨q, k⟩ := G_poly (m () / 2) (u a + (e a % 2 : ℕ) + ((n - 1) / 2 + 1))
    refine ⟨q, fun s ks => ?_⟩
    rw [gaussian_moment_real _ ((hs s ks).2 a) _ (psi_chR_eq e u (fun _ _ => Loc.realCharHom_apply _ _ _) a), if_pos c, ← k _ (p a s ks)]
    have : m () = e a % 2 + 2 * (m () / 2) := by grind
    have : (m () : ℂ) = (e a % 2 : ℕ) + 2 * (m () / 2 : ℕ) := by exact_mod_cast this
    congr 1; linear_combination this
  · exact ⟨0, fun s ks => by
      rw [gaussian_moment_real _ ((hs s ks).2 a) _ (psi_chR_eq e u (fun _ _ => Loc.realCharHom_apply _ _ _) a), if_neg c]; simp⟩
end LocalHarmonicAnalysis.Lr.Z
namespace LocalHarmonicAnalysis.Lr
open Z AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem complexExponents_of_iwasawaLebesgueMeasure (h : IwasawaLebesgueMeasure ℂ) : ComplexCommonCoefficientExponents := by
  intro n k k' u u' F F0 c c'
  obtain ⟨N, hN⟩ := ex_N u u'
  let μ : Measure (Mt ℂ n) := Measure.addHaar
  refine map_eq_of_prod_shift_eq _ _ ((n - 1) / 2 + 1) N fun s hs => ?_
  obtain ⟨s0, a, a'⟩ := hN s hs
  obtain ⟨P, hP⟩ := nonvan h μ c τC_norm F0 (omC k u (ω := Loc.complexCharHom 0 s) (by simp [Loc.complexCharHom, chC, s0]) (fun _ _ => rfl) a)
    (Loc.contDiffOn_complexCharHom _ _).continuousOn fun l => ⟨fun b => if b then (l 1 - l I * I) / 2 else (l 1 + l I * I) / 2, fun t => by
      have : t = t.re • (1 : ℂ) + t.im • I := by simp
      conv_lhs => rw [this, map_add, map_smul, map_smul]
      apply Complex.ext <;> simp [τC] <;> ring⟩
  exact mul_right_cancel₀ hP ((bC h μ c s0 a P).symm.trans (bC h μ c' s0 a' P))
theorem zetaR (h : IwasawaLebesgueMeasure ℝ) : RealCommonCoefficientExponents := by
  intro n e e' u u' F F0 c c'
  obtain ⟨N, hN⟩ := ex_N u u'
  let μ : Measure (Mt ℝ n) := Measure.addHaar
  have nv (s : ℕ) (hs : N ≤ s) : ∃ P, GaussianPolynomialIntegral μ τR F (Loc.realCharHom 0 s) P ≠ 0 :=
    nonvan h μ c τR_norm F0 (omR e u (realCharHom_zero_apply_zero (hN s hs).1) (fun _ _ => Loc.realCharHom_apply _ _ _) (hN s hs).2.1)
      (Loc.contDiffOn_realCharHom _ _).continuousOn fun l => ⟨fun _ => l 1, fun t => by
        have : t = t • (1 : ℝ) := by simp
        conv_lhs => rw [this, map_smul]
        simp [τR, mul_comm]⟩
  refine ⟨map_eq_of_prod_shift_eq _ _ ((n - 1) / 2 + 1) N fun s hs => ?_, fun z => ?_⟩
  · obtain ⟨P, hP⟩ := nv s hs
    obtain ⟨s0, a, a'⟩ := hN s hs
    exact mul_right_cancel₀ hP ((bR h μ c s0 a P).symm.trans (bR h μ c' s0 a' P))
  obtain ⟨P, hP⟩ := nv N le_rfl
  obtain ⟨r, p, hp⟩ := aR h μ c (fun s hs => ⟨(hN s hs).1, (hN s hs).2.1⟩) P
  obtain ⟨r', p', hp'⟩ := aR h μ c' (fun s hs => ⟨(hN s hs).1, (hN s hs).2.2⟩) P
  have g (x : Fin n → ℂ) (s : ℕ) (k : ∀ a, 0 < (s + x a).re) : ∏ a, Gammaℝ ((s + 2 : ℕ) + x a) =
      (∏ a, Gammaℝ (s + x a)) * (∏ a, (s + x a)) * ∏ _a : Fin n, (2 * π : ℂ)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [show ((s + 2 : ℕ) : ℂ) + x a = s + x a + 2 by push_cast; ring,
      Gammaℝ_add_two fun z => by simpa [z] using k a]
    ring
  have := cls_eq (fun a => u a + (e a % 2 : ℕ) + ((n - 1) / 2 + 1)) (fun a => u' a + (e' a % 2 : ℕ) + ((n - 1) / 2 + 1)) p p'
    (by rintro rfl; simp [hp N le_rfl] at hP) (by rintro rfl; simp [hp' N le_rfl] at hP) N
    (fun s hs => by
      have e1 := (hp s hs).symm.trans (hp' s hs)
      have e2 := (hp (s + 2) (by omega)).symm.trans (hp' (s + 2) (by omega))
      rw [g _ s fun a => r a s hs, g _ s fun a => r' a s hs, ← mul_assoc, ← mul_assoc (p'.eval _)] at e2
      have e3 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => by simp [Real.pi_ne_zero]) e2
      refine mul_right_cancel₀ ((Finset.prod_ne_zero_iff (s := Finset.univ)).2 fun a _ =>
        Gammaℝ_ne_zero_of_re_pos (r a s hs)) ?_
      rw [Nat.cast_add, Nat.cast_ofNat] at e3
      linear_combination p'.eval (s : ℂ) * e3 - p'.eval (s + 2 : ℂ) *
        (∏ a, (s + (u' a + (e' a % 2 : ℕ) + ((n - 1) / 2 + 1)))) * e1) (z + ((n - 1) / 2 + 1))
  have t (e : ℕ) (u : ℂ) : (∃ m : ℤ, u + e = z + 2 * m) ↔
      ∃ m : ℤ, u + (e % 2 : ℕ) + ((n - 1) / 2 + 1) = z + ((n - 1) / 2 + 1) + 2 * m := by
    have : (e : ℂ) = (e % 2 : ℕ) + 2 * (e / 2 : ℕ) := by exact_mod_cast (Nat.mod_add_div e 2).symm
    exact ⟨fun ⟨m, h⟩ => ⟨m - (e / 2 : ℕ), by rw [Int.cast_sub, Int.cast_natCast]; linear_combination h - this⟩,
      fun ⟨m, h⟩ => ⟨m + (e / 2 : ℕ), by rw [Int.cast_add, Int.cast_natCast]; linear_combination h + this⟩⟩
  convert this using 3 <;> exact t _ _
end LocalHarmonicAnalysis.Lr
end
end
