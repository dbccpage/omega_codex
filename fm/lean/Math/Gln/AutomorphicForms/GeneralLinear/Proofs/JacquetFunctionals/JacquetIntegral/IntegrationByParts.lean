import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem rowUnipotent_val_eq_of (x : Fin n → 𝕜) : (JacquetFunctionals.ur x).val = of fun a b => (if a = b then 1 else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0 := by
  have h : IsUnit (of fun (a b : Fin (n + 1)) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · have : ∀ i : Fin (n + 1), (of fun (a b : Fin (n + 1)) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) i i = 1 := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.succ_ne_zero]
      simp only [this, Finset.prod_const_one, isUnit_one]
    · intro a b hab
      have h1 : a ≠ b := ne_of_gt hab
      have h2 : a ≠ 0 := by
        intro h0; subst h0; exact absurd hab (by simp)
      simp [h1, h2]
  unfold JacquetFunctionals.ur gm
  rw [dif_pos h]; rfl

theorem superdiagonal_rowUnipotent (x : Fin n → 𝕜) : SymmetricFunctions.sup 0 (JacquetFunctionals.ur x) = ∑ b, if b.val = 0 then x b else 0 := by
  unfold SymmetricFunctions.sup
  rw [rowUnipotent_val_eq_of, Fin.sum_univ_succ]
  have h2 : ∀ i : Fin n, (∑ b : Fin (n + 1), if 0 ≤ i.succ.val ∧ i.succ.val + 1 = b.val then (of fun (a b : Fin (n + 1)) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) i.succ b else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · have : i.succ ≠ b := by
        intro e; rw [← e] at h; omega
      simp [this, Fin.succ_ne_zero]
    · rfl
  simp only [h2, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, eq_comm]

theorem core [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (φ φ' g : (Fin n → 𝕜) → ℂ) (W : (Fin n → 𝕜) → ℝ) (v : Fin n → 𝕜) (κ : ℂ) (A A' : ℝ)
    (hW : Integrable (fun x => W x * (1 + ‖x‖)) (Measure.pi fun _ => μ)) (hc : Continuous φ) (hc' : Continuous φ') (hg : Continuous g)
    (hb : ∀ x, ‖φ x‖ ≤ A * W x) (hb' : ∀ x, ‖φ' x‖ ≤ A' * W x) (hgb : ∀ x, ‖g x‖ ≤ 1 + ‖x‖)
    (hd : ∀ x, HasDerivAt (fun t : ℝ => φ (x + t • v)) (φ' x) 0) (hgd : ∀ x, HasDerivAt (fun t : ℝ => g (x + t • v)) (κ * g x) 0) :
    Integrable (fun x => φ x * g x) (Measure.pi fun _ => μ) ∧ Integrable (fun x => φ' x * g x) (Measure.pi fun _ => μ) ∧
      ∫ x, φ' x * g x ∂(Measure.pi fun _ => μ) = -κ * ∫ x, φ x * g x ∂(Measure.pi fun _ => μ) := by
  have key : ∀ (f : (Fin n → 𝕜) → ℂ) (a : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ a * W x) → Integrable (fun x => f x * g x) (Measure.pi fun _ => μ) := by
    intro f a hf hfb
    refine Integrable.mono' (hW.const_mul a) (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (hfb x) (hgb x) (norm_nonneg _) ((norm_nonneg _).trans (hfb x))
  have i1 := key φ A hc hb
  have i2 := key φ' A' hc' hb'
  refine ⟨i1, i2, ?_⟩
  have i3 : Integrable (fun x => φ x * (κ * g x)) (Measure.pi fun _ => μ) := by
    have := i1.const_mul κ
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only []; ring
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := Measure.pi fun _ : Fin n => μ) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := φ) (f' := φ') (g := g) (g' := fun x => κ * g x) (v := v) i2 i3 i1 (fun x _ => hd x) (fun x _ => hgd x)
  simp only [ContinuousLinearMap.mul_apply'] at this
  have e : ∫ x, φ x * (κ * g x) ∂(Measure.pi fun _ => μ) = κ * ∫ x, φ x * g x ∂(Measure.pi fun _ => μ) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e] at this
  rw [neg_mul, this, neg_neg]

end GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
