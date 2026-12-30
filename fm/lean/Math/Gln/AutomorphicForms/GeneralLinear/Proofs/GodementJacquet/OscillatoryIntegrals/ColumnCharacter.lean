import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.RightTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {F : (Fin l → ℝ) → ℂ} {Φ : GL (Fin n) ℝ → ℂ}

theorem du (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΦ : HasUniformModerateGrowth₂ r Φ) (hln : l < n) (hF : Bump l F)
    (x' : Fin l → ℝ) (g : GL (Fin n) ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => osc l F Φ (col l (u • x') * g))
      (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ) * osc l F Φ (col l (s • x') * g)) s := by
  obtain ⟨r', M, A, h⟩ := ho n l r F hl hln hF
  set h0 : GL (Fin n) ℝ := col l (s • x') * g with hh0
  have hU : HasUniformModerateGrowth₂ r fun z : GL (Fin n) ℝ => Φ (z * h0) := (h Φ hΦ).2.2.2.2 h0
  obtain ⟨-, hS, hw, -, -⟩ := h _ hU
  have e : (fun u : ℝ => osc l F Φ (col l (u • x') * g)) =
      fun u => osc l F (fun z => Φ (z * h0)) (col l ((u - s) • x')) := by
    funext u
    rw [osc_right_translate, hh0, ← mul_assoc, ← ((hm ℝ n).col l _ _).2.1, ← add_smul, sub_add_cancel]
  rw [e]
  have h2 : ∀ u : ℝ, (col l ((u - s) • x') : GL (Fin n) ℝ).val =
      (col l ((s - s) • x') : GL (Fin n) ℝ).val + (u - s) • ((col l x' : GL (Fin n) ℝ).val - 1) := fun u => by
    rw [col_smul_val, col_smul_val, sub_self, zero_smul, add_zero]
  have h3 := (hr n _ hS.1).2.2.2.2 (fun u : ℝ => (col l ((u - s) • x') : GL (Fin n) ℝ)) _ s (Eventually.of_forall h2)
  have e1 : (col l ((s - s) • x') : GL (Fin n) ℝ) = 1 := by rw [sub_self, zero_smul, col_zero']
  simp only [e1] at h3
  have e2 : ((1 : GL (Fin n) ℝ).inv * ((col l x' : GL (Fin n) ℝ).val - 1)) = (col l x' : GL (Fin n) ℝ).val - 1 :=
    Matrix.one_mul _
  rw [e2, sum_col_sub_one_mul_eq_sum hln] at h3
  refine h3.congr_deriv ?_
  have e3 : ∀ a : Fin l, wd [(Fin.castLE hln.le a, ⟨l, hln⟩)] (osc l F fun z => Φ (z * h0)) 1 =
      (if a.val + 1 = l then 2 * Real.pi * I else 0) * osc l F Φ h0 := fun a => by
    rw [hw, Iab hl hm hr ho hU hln hF a, osc_right_translate, one_mul]
  simp only [e3]
  unfold lastEntry
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · ring
  · simp

theorem eq_l (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΦ : HasUniformModerateGrowth₂ r Φ) (hln : l < n) (hF : Bump l F)
    (x' : Fin l → ℝ) (g : GL (Fin n) ℝ) :
    osc l F Φ (col l x' * g) = exp (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ)) * osc l F Φ g := by
  set c : ℂ := 2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ) with hc
  set u : ℝ → ℂ := fun t => osc l F Φ (col l (t • x') * g) with hu
  have hd : ∀ s, HasDerivAt u (c * u s) s := fun s => du hl hm hr ho hΦ hln hF x' g s
  have hv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => exp (-(c * t)) * u t) 0 s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => exp (-(c * t))) (exp (-(c * s)) * -(c * 1)) s :=
      (((hasDerivAt_id s).ofReal_comp.const_mul c).neg).cexp
    refine (h1.mul (hd s)).congr_deriv ?_
    ring
  have h01 := is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) 1 0
  simp only [hu, one_smul, zero_smul, col_zero', one_mul, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero] at h01
  rw [← h01, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
