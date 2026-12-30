import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations

open Filter Complex MeasureTheory Set
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelWeight
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_eq_one_of_norm_eq_one₂ (w : 𝕜ˣ) (hw : ‖w.val‖ = 1) : md w.val = 1 := by simp [md, hw]

def HasCircleWeight (i : ℤ) (k : 𝕜ˣ → ℂ) : Prop := ∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → k (w * t) = ch (i, 0) w * k t

theorem wt_gen (hch : ModulusCharacterKernelRules) (i : ℤ) (x : CharacterEntry) (G : ℝ → ℂ) :
    HasCircleWeight i (fun t : 𝕜ˣ => ch (i + x.1, 0) t * G (md t.val) / ch x t) := by
  obtain ⟨hm, -, -, hx, hadd, -, -, -⟩ := hch 𝕜
  intro w t hw
  have e1 : ((i + x.1, 0) : CharacterEntry) = (i, 0) + (x.1, 0) := by ext <;> simp
  have e2 : ch x w = ch (x.1, 0) w := by
    rw [((hx x).2.2 w w).2.2.2.2.2, modulus_eq_one_of_norm_eq_one₂ w hw]; simp
  have n1 := ((hx (x.1, 0)).2.2 w w).2.1
  have n2 := ((hx x).2.2 t t).2.1
  simp only
  rw [Units.val_mul, hm, modulus_eq_one_of_norm_eq_one₂ w hw, one_mul, ((hx (i + x.1, 0)).2.2 w t).1, ((hx x).2.2 w t).1, e2]
  rw [e1, hadd (i, 0) (x.1, 0) w]
  field_simp

theorem wt_cvU [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (hhu : UnitsIntegralIsHaar)
    (i : ℤ) (k k' : 𝕜ˣ → ℂ) (hk : HasCircleWeight i k) : HasCircleWeight i (cvU μ k k') := by
  obtain ⟨hB, ν, hν, hI⟩ := hhu 𝕜 μ hμ
  intro w t hw
  unfold cvU
  rw [(hI _).2, (hI _).2, ← integral_mul_left_eq_self _ w, ← integral_const_mul]
  congr 1; ext u
  rw [hk w u hw, mul_div_mul_left_eq_div, mul_assoc]

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → ListKernelWeight := by
  intro hch hhu 𝕜 _ _ _ μ hμ i k₀ L hL w t hw
  cases L with
  | nil => exact absurd rfl hL
  | cons x L =>
    constructor
    · exact wt_cvU μ hμ hhu i _ _ (wt_gen hch i x
        (fun r => ∫ y : ℝ, GaussianGammaProductLeft 𝕜 {(i + x.1, 0)} (y * I) * exp (y * I * Real.log r))) w t hw
    · exact wt_cvU μ hμ hhu i _ _ (wt_gen hch i x
        (fun r => ∫ y : ℝ, GaussianGammaProductRight 𝕜 {(i + x.1, 0)} (y * I) * exp (y * I * Real.log r))) w t hw

end GeneralLinearForms.Proofs₂.ConvolutionKernelWeight
