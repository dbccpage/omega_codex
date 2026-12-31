import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.DirectionalDerivatives

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev tp : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
def ConjugatedByCellPoint (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (x : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  (sg (n + 1) * ur x).val * X * (sg (n + 1) * ur x)⁻¹.val

theorem lie_derivative_cell_formula (k1b : LieDerivativeRules) (k1c : ChainRuleAlongCurve) {M : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries M) {φ : GL (Fin n) 𝕜 → ℂ} (hφ : Sm φ)
    {β : (Fin n → 𝕜) → ℂ} (hβ : Differentiable ℝ β)
    (hres : ∀ h x, F (up n.le_succ h * sg (n + 1) * ur x) = β x * φ h * mp h.val.det (1 / 2)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜) :
    li X F (up n.le_succ h * sg (n + 1) * ur x) = (β x * li (bk (ConjugatedByCellPoint X x)) φ h +
      ((1 / 2 * (dd 𝕜 * RCLike.re (bk (ConjugatedByCellPoint X x)).trace : ℝ)) + kp (M.getD n 0) n (ConjugatedByCellPoint X x (Fin.last n) (Fin.last n))) * β x * φ h +
      fderiv ℝ β x (fun j => ConjugatedByCellPoint X x (Fin.last n) j.castSucc) * φ h) * mp h.val.det (1 / 2) := by
  have e : X = (sg (n + 1) * ur x)⁻¹.val * ConjugatedByCellPoint X x * (sg (n + 1) * ur x).val := by
    simp only [ConjugatedByCellPoint, Matrix.mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  conv_lhs => rw [e, split (ConjugatedByCellPoint X x)]
  simp only [Matrix.mul_add, Matrix.add_mul, lieDeriv_add_left k1b hF.1, Pi.add_apply, mul_assoc (up n.le_succ h)]
  rw [D1 k1c hF hres hφ, D2 k1c hF hres, D3 k1c hF hres, D4 k1c hF hβ hres, ← mul_assoc (up n.le_succ h), hres]
  ring

theorem contDiff_ur_val_apply (a k : Fin (n + 1)) : ContDiff ℝ tp (fun x : Fin n → 𝕜 => (ur x).val a k) := by
  simp only [(JacquetUnipotentRow.main 𝕜 n).1]
  refine contDiff_const.add ?_
  split_ifs
  · refine Fin.cases ?_ (fun j => ?_) k
    · exact contDiff_const
    · exact contDiff_apply ℝ 𝕜 j
  · exact contDiff_const

theorem contDiff_Zx_apply (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (a b : Fin (n + 1)) : ContDiff ℝ tp (fun x : Fin n → 𝕜 => ConjugatedByCellPoint X x a b) := by
  obtain ⟨-, -, u3, u4, u5, u6, u7⟩ := JacquetUnipotentRow.main 𝕜 n
  have h1 : ∀ a k, ContDiff ℝ tp (fun x : Fin n → 𝕜 => (sg (n + 1) * ur x).val a k) := by
    intro a k
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [u7]; exact contDiff_ur_val_apply _ _
    · simp only [u6]; exact contDiff_ur_val_apply _ _
  have h2 : ∀ a k, ContDiff ℝ tp (fun x : Fin n → 𝕜 => (sg (n + 1) * ur x)⁻¹.val a k) := by
    intro a k
    simp only [_root_.mul_inv_rev, u3]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [u5]; exact (contDiff_ur_val_apply a 0).comp contDiff_neg
    · simp only [u4]; exact (contDiff_ur_val_apply a i.succ).comp contDiff_neg
  simp only [ConjugatedByCellPoint, Matrix.mul_apply, Finset.sum_mul]
  exact ContDiff.sum fun c _ => ContDiff.sum fun d _ => ((h1 _ _).mul contDiff_const).mul (h2 _ _)

theorem contDiff_ofReal_re_comp {e : (Fin n → 𝕜) → 𝕜} (h : ContDiff ℝ tp e) : ContDiff ℝ tp (fun x => ((RCLike.re (e x) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ((RCLike.reCLM (K := 𝕜)).contDiff.comp h)
theorem contDiff_ofReal_im_comp {e : (Fin n → 𝕜) → 𝕜} (h : ContDiff ℝ tp e) : ContDiff ℝ tp (fun x => ((RCLike.im (e x) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ((RCLike.imCLM (K := 𝕜)).contDiff.comp h)

theorem Bp_contDiff_mul {c β : (Fin n → 𝕜) → ℂ} (hc : ContDiff ℝ tp c) (hβ : IsSmoothCompactlySupported β) : IsSmoothCompactlySupported (fun x => c x * β x) :=
  ⟨hc.mul hβ.1, hβ.2.mul_left⟩
theorem Bp_add_of_Bp {β β' : (Fin n → 𝕜) → ℂ} (h : IsSmoothCompactlySupported β) (h' : IsSmoothCompactlySupported β') : IsSmoothCompactlySupported (fun x => β x + β' x) :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem Bp_fderiv_apply {y : (Fin n → 𝕜) → Fin n → 𝕜} {β : (Fin n → 𝕜) → ℂ} (hy : ∀ j, ContDiff ℝ tp (fun x => y x j)) (hβ : IsSmoothCompactlySupported β) :
    IsSmoothCompactlySupported (fun x => fderiv ℝ β x (y x)) := by
  refine ⟨(hβ.1.fderiv_right (m := tp) le_rfl).clm_apply (contDiff_pi.2 hy), ?_⟩
  refine (hβ.2.fderiv (𝕜 := ℝ)).mono ?_
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  intro h0; apply hx; rw [h0]; rfl

end GeneralLinearForms.Proofs₂.CellWordDerivatives
