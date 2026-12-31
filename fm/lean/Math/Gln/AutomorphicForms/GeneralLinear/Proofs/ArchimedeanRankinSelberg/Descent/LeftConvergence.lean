import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.LeftIntegralIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
variable {𝕜 : Type} [RCLike 𝕜]

lemma mp_eq (t : 𝕜) (ht : t ≠ 0) (s : ℝ) : mp t (s : ℂ) = ((md t ^ s : ℝ) : ℂ) := by
  unfold mp
  rw [Real.rpow_def_of_pos (md_pos ht), ofReal_exp]; push_cast; ring_nf

lemma blockDiag_eq_mul {i l : ℕ} (m₁ : GL (Fin i) 𝕜) (m₂ : GL (Fin l) 𝕜) : bl m₁ m₂ = bl m₁ 1 * bl 1 m₂ := by
  ext1; simp [bl, fromBlocks_multiply]

lemma detUnit_mul₂ {n : ℕ} (p q : GL (Fin n) 𝕜) : dt (p * q) = dt p * dt q := by simp [dt]

lemma det_val_eq_dt_val {n : ℕ} (h : GL (Fin n) 𝕜) : h.val.det = (dt h).val := by simp [dt]

lemma pw1 (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (l : ℕ) : y ^ ((l : ℝ) / 2) * (y * z) ^ ((((1 + l : ℕ) : ℝ) - 1) / 2) * (y⁻¹) ^ l = z ^ ((l : ℝ) / 2) := by
  have e : (((1 + l : ℕ) : ℝ) - 1) / 2 = (l : ℝ) / 2 := by push_cast; ring
  have h : y ^ ((l : ℝ) / 2) * y ^ ((l : ℝ) / 2) = y ^ l := by rw [← Real.rpow_add hy, add_halves, Real.rpow_natCast]
  rw [e, Real.mul_rpow hy.le hz.le, inv_pow]
  have : y ^ l ≠ 0 := (pow_pos hy l).ne'
  calc _ = (y ^ ((l : ℝ) / 2) * y ^ ((l : ℝ) / 2)) * (y ^ l)⁻¹ * z ^ ((l : ℝ) / 2) := by ring
    _ = _ := by rw [h]; field_simp

lemma pw2 (z : ℝ) (hz : 0 < z) (l : ℕ) : z ^ ((1 : ℝ) / 2) * z ^ (((l : ℝ) - 1) / 2) = z ^ ((l : ℝ) / 2) := by
  rw [← Real.rpow_add hz]; congr 1; ring

lemma sL_eq [MeasurableSpace 𝕜] (μ : Measure 𝕜) {l : ℕ} (F : GL (Fin (1 + l)) 𝕜 → ℂ) (g : GL (Fin (1 + l)) 𝕜) (v : Fin l → Fin 1 → 𝕜) (k : 𝕜ˣ → ℂ) (b : 𝕜ˣ)
    (Θ : Mx l 𝕜 → ℂ) : sL μ k (dF F g v) b Θ =
      GeneralLinearIntegral μ fun h => Θ h.val * F (bl 1 h * lo v * g) * ((md (dt h).val ^ ((l : ℝ) / 2) : ℝ) : ℂ) * k (b * dt h) := by
  unfold sL dF
  congr 1; funext h
  have e := congrArg (fun r : ℝ => (r : ℂ)) (pw2 _ (md_pos (dt h).ne_zero) l)
  simp only [ofReal_mul] at e
  have e2 : mp h.val.det (1 / 2) = ((md (dt h).val ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← mp_eq _ (dt h).ne_zero, det_val_eq_dt_val]; push_cast; rfl
  rw [e2]
  linear_combination (Θ h.val * F (bl 1 h * lo v * g) * k (b * dt h)) * e

lemma hP (hgi : St_gi) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) {l : ℕ} (F : GL (Fin (1 + l)) 𝕜 → ℂ)
    (hF : LG (MonoidHom.id _) F) (c : GL (Fin (1 + l)) 𝕜) (Θ : 𝓢(Mx l 𝕜, ℂ)) (M : ℝ) :
    ∃ τ, M ≤ τ ∧ IGc μ (fun h : GL (Fin l) 𝕜 => Θ h.val * F (bl 1 h * c) * ((md (dt h).val ^ ((l : ℝ) / 2) : ℝ) : ℂ) * ((md (dt h).val ^ τ : ℝ) : ℂ)) := by
  obtain ⟨σ, hσ, i1, -⟩ := hgi 𝕜 μ hμ l _ (jl 1 l) (fun y => F (y * c)) (lg_mul_right F hF _ (continuous_jl 1 l) (bn_jl_of_bn 1 l) c) ((l : ℝ) / 2 + M) Θ 1
  refine ⟨σ + M, by linarith, ?_⟩
  have e : (fun h : GL (Fin l) 𝕜 => Θ h.val * F (bl 1 h * c) * ((md (dt h).val ^ ((l : ℝ) / 2) : ℝ) : ℂ) * ((md (dt h).val ^ (σ + M) : ℝ) : ℂ)) =
      fun x => Θ x.val * (fun y => F (y * c)) (1 * jl 1 l x) * ((md (dt x).val ^ (σ + ((l : ℝ) / 2 + M)) : ℝ) : ℂ) := by
    funext h
    beta_reduce
    rw [one_mul, jl_eq_bl_one, mul_assoc, ← ofReal_mul, ← Real.rpow_add (md_pos (dt h).ne_zero)]
    congr 3; ring
  rw [e]; exact i1

end GeneralLinearForms.Proofs₂.DescentLeftSide
