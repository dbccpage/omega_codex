import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.UniformContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassPreservationContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.RealClassPreservation (int_par bd_par)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding commute_place_embedding)
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (vl isOpenEmbedding_vl₂)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem cpt_gl {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) : HasCompactSupport fun x : GL (Fin n) 𝕜 => κ x.val := by
  refine HasCompactSupport.intro (K := vl ⁻¹' tsupport κ) (isOpenEmbedding_vl₂.isInducing.isCompact_preimage' h.2.1 fun x hx => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := h.2.2 hx
    exact ⟨u, hu⟩
  · exact image_eq_zero_of_notMem_tsupport hx

theorem placeProjection_continuous (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.gI i : GL (Fin n) (RankinSelbergDefinitions.EE k) → GL (Fin n) 𝕜) := by
  have : Continuous (fun x : RankinSelbergDefinitions.EE k => A.E x i) := (continuous_apply i).comp A.cont
  exact Continuous.units_map _ (Continuous.matrix_map continuous_id this)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ν : Measure (GL (Fin n) 𝕜)} [ν.IsHaarMeasure]
  (hν : ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F ν) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂ν) (A : UniformInfinitePlaces k 𝕜 ι)
include hν

theorem cJn (i : ι) (F : GL (Fin n) 𝕜 → ℂ) (w : G k n → ℂ) (g : G k n) : cJ μ A i F w g = ∫ h, F h * w (g * jA A i h) ∂ν := (hν _).2

variable {b : GL (Fin n) 𝕜 → ℂ} (hb : Continuous b) (hs : HasCompactSupport b) {w : G k n → ℂ} (hw : Continuous w) {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C)
include hb hs hw hC

theorem U1 (i : ι) : IsUniformlyContinuousAlongPlace A i (cJ μ A i b w) := by
  haveI : LocallyCompactSpace (GL (Fin n) 𝕜) := isOpenEmbedding_vl₂.locallyCompactSpace
  intro ε hε
  have t := (l1c ν hb hs).mul_const C
  rw [zero_mul] at t
  filter_upwards [t.eventually_le_const hε] with y hy g
  rw [cJn hν, cJn hν]
  have := norm_integral_translate_sub_le ν hb hs (W := fun h => w (g * jA A i h)) (hw.comp (continuous_const.mul (continuous_place_embedding A i))) (fun h => hC _) y
  simp only [map_mul, ← mul_assoc] at this ⊢
  exact this.trans hy

theorem U2 {i j : ι} (hij : i ≠ j) (h : IsUniformlyContinuousAlongPlace A i w) : IsUniformlyContinuousAlongPlace A i (cJ μ A j b w) := by
  intro ε hε
  have hI : Integrable b ν := hb.integrable_of_hasCompactSupport hs
  have c0 : 0 ≤ ∫ h, ‖b h‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  filter_upwards [h (ε / ((∫ h, ‖b h‖ ∂ν) + 1)) (by positivity)] with y hy g
  rw [cJn hν, cJn hν, ← integral_sub (int_par ν hI (K := fun h => w (g * jA A i y * jA A j h)) (hw.comp (continuous_const.mul (continuous_place_embedding A j))) fun _ => hC _)
    (int_par ν hI (K := fun h => w (g * jA A j h)) (hw.comp (continuous_const.mul (continuous_place_embedding A j))) fun _ => hC _)]
  simp only [← mul_sub]
  refine (bd_par ν hI (C := ε / ((∫ h, ‖b h‖ ∂ν) + 1)) fun h => ?_).trans ?_
  · rw [mul_assoc g, (commute_place_embedding A hij y h).eq, ← mul_assoc]; exact hy _
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end GeneralLinearForms.Proofs₂.ClassPreservationContinuity
