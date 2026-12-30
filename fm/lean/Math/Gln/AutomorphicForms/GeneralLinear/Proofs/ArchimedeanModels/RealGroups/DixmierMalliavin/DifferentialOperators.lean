import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.SmoothCoefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev Q (n : ℕ) : Type := Fin n × Fin n × Bool
def tM (X : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 := fun a b => X a b
def bm (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (p : Q n) : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)
def bs (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (p : Q n) : Mx n 𝕜 := tM (bm 𝕜 p)

theorem mat_dec (w : Mx n 𝕜) : w = ∑ p : Q n, (if p.2.2 then RCLike.im (w p.1 p.2.1) else RCLike.re (w p.1 p.2.1) : ℝ) • (bs 𝕜 p : Mx n 𝕜) := by
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Fintype.sum_prod_type, Fintype.sum_bool, bs, bm, tM]
  rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp),
    Finset.sum_eq_single b (fun b' _ h => by simp [h]) (by simp)]
  simp only [Matrix.single_apply, and_self, if_true, Bool.false_eq_true, if_false]
  have := RCLike.re_add_im (w a b)
  simp only [RCLike.real_smul_eq_coe_mul, mul_one]
  rw [add_comm]; exact this.symm

def mulR (X : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun x => (Matrix.of x * X : Matrix (Fin n) (Fin n) 𝕜)
    map_add' := fun x y => Matrix.add_mul (Matrix.of x) (Matrix.of y) X
    map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) X }

theorem Sm_fld_of_Sm {h : GL (Fin n) 𝕜 → ℂ} (hh : Sm h) (p : Q n) : Sm (fld p h) := by
  refine smooth_of_contDiffOn (Ψ := fun y => fderiv ℝ (ex0 h) y (mulR (bm 𝕜 p) y)) (fun g => ?_) ?_
  · exact lie_eq hh _ g
  · exact (contDiffOn_fderiv_smooth U_open ((smooth_iff_contDiffOn_extendZero h).1 hh)).clm_apply (mulR (bm 𝕜 p)).contDiff.contDiffOn

theorem smoothGL_wordDeriv {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (Q n)) : Sm (wordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact Sm_fld_of_Sm ih p

theorem smoothGL_translate_left {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) : Sm (fun x => f (g * x)) := by
  intro g'
  obtain ⟨Φ, h1, h2⟩ := hf (g * g')
  exact ⟨Φ, h1, fun h => by rw [← h2 h, mul_assoc]⟩

theorem wdk_comp_mul_left (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (w : List (Q n)) : wordDerivative w (fun x => f (g * x)) = fun x => wordDerivative w f (g * x) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w fun x => f (g * x)) = fun x => fld p (wordDerivative w f) (g * x)
    rw [ih]
    funext x
    simp only [fld, lie, mul_assoc]

theorem deriv_extendByZero_eq_sum {h : GL (Fin n) 𝕜 → ℂ} (hh : Sm h) (v : Mx n 𝕜) {y : Mx n 𝕜} (hy : y ∈ U n 𝕜) :
    D v (ex0 h) y = ∑ p : Q n, coef v p y * ex0 (fld p h) y := by
  obtain ⟨x, rfl⟩ := exists_toMatrix_eq_of_mem hy
  have hv : v = mulL x.val (tM ((Matrix.of (vl x))⁻¹ * Matrix.of v)) := by
    have e : x.val * (x.val⁻¹ * Matrix.of v) = Matrix.of v :=
      Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit)
    funext a b
    exact (Matrix.ext_iff.2 e a b).symm
  conv_lhs => rw [hv, mat_dec (tM ((Matrix.of (vl x))⁻¹ * Matrix.of v))]
  show fderiv ℝ (ex0 h) (vl x) _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, extendZero_apply_toMatrix]
  have : fld p h x = fderiv ℝ (ex0 h) (vl x) (mulL x.val (bs 𝕜 p)) := lie_eq hh _ x
  rw [this, Complex.real_smul]
  congr 1
  unfold coef
  split_ifs <;> rfl

def IsSupportedDifferentialOperator (K : Set (Mx n 𝕜)) (T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ) : Prop := ∃ (S : Finset (List (Q n))) (b : List (Q n) → Mx n 𝕜 → ℂ), (∀ w, Good K (b w)) ∧
  ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → ∀ y, T f y = ∑ w ∈ S, b w y * ex0 (wordDerivative w f) y

variable {K : Set (Mx n 𝕜)}

theorem IsSupportedDifferentialOperator.single {c : Mx n 𝕜 → ℂ} (hc : Good K c) (w : List (Q n)) : IsSupportedDifferentialOperator K (fun f y => c y * ex0 (wordDerivative w f) y) :=
  ⟨{w}, fun _ => c, fun _ => hc, fun f _ y => by simp⟩

theorem IsSupportedDifferentialOperator.zero : IsSupportedDifferentialOperator K (fun _ _ => 0) := ⟨∅, fun _ _ => 0, fun _ => good_zero K, fun f _ y => by simp⟩

theorem IsSupportedDifferentialOperator.add {T T' : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (h : IsSupportedDifferentialOperator K T) (h' : IsSupportedDifferentialOperator K T') : IsSupportedDifferentialOperator K (fun f y => T f y + T' f y) := by
  obtain ⟨S, b, h1, h2⟩ := h
  obtain ⟨S', b', h1', h2'⟩ := h'
  refine ⟨S ∪ S', fun w y => (if w ∈ S then b w y else 0) + (if w ∈ S' then b' w y else 0), fun w => ?_, fun f hf y => ?_⟩
  · refine Good.add ?_ ?_
    · by_cases hw : w ∈ S
      · simpa [hw] using h1 w
      · simpa [hw] using good_zero K
    · by_cases hw : w ∈ S'
      · simpa [hw] using h1' w
      · simpa [hw] using good_zero K
  · beta_reduce
    rw [h2 f hf y, h2' f hf y]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

theorem IsSupportedDifferentialOperator.neg {T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (h : IsSupportedDifferentialOperator K T) : IsSupportedDifferentialOperator K (fun f y => -T f y) := by
  obtain ⟨S, b, h1, h2⟩ := h
  refine ⟨S, fun w y => -b w y, fun w => ⟨(h1 w).1.neg, ?_⟩, fun f hf y => ?_⟩
  · have : tsupport (fun y => -b w y) = tsupport (b w) := by
      unfold tsupport; congr 1; ext y; simp
    rw [this]; exact (h1 w).2
  · beta_reduce
    rw [h2 f hf y, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring

theorem IsSupportedDifferentialOperator.sum {ι : Type} (s : Finset ι) {T : ι → (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (h : ∀ i ∈ s, IsSupportedDifferentialOperator K (T i)) : IsSupportedDifferentialOperator K (fun f y => ∑ i ∈ s, T i f y) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsSupportedDifferentialOperator.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsSupportedDifferentialOperator.congr {T T' : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (h : IsSupportedDifferentialOperator K T) (e : ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → ∀ y, T' f y = T f y) : IsSupportedDifferentialOperator K T' := by
  obtain ⟨S, b, h1, h2⟩ := h
  exact ⟨S, b, h1, fun f hf y => by rw [e f hf y, h2 f hf y]⟩

end GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
