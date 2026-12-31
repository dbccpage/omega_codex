import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.MultiplicationDeterminants

open MeasureTheory Measure
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity

theorem wd_map {α : Type} [MeasurableSpace α] (μ : Measure α) (d : α → ℝ≥0∞) (hd : Measurable d) (φ : α → α)
    (hφ : Measurable φ) (c : ℝ≥0∞) (c0 : c ≠ 0) (c1 : c ≠ ∞) (hm : μ.map φ = c⁻¹ • μ) (hc : ∀ x, d x = c * d (φ x)) :
    (μ.withDensity d).map φ = μ.withDensity d := by
  ext A hA
  rw [map_apply hφ hA, withDensity_apply _ (hφ hA), withDensity_apply _ hA, setLIntegral_congr_fun (hφ hA) fun x _ => hc x,
    lintegral_const_mul (f := fun x => d (φ x)) _ (hd.comp hφ), ← setLIntegral_map hA hd hφ, hm, restrict_smul, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel c0 c1, one_mul]

variable {V : Type} [NormedRing V] [NormedAlgebra ℝ V] [FiniteDimensional ℝ V]

def D (g : V) : ℝ := LinearMap.det (LinearMap.mulLeft ℝ g)

theorem D_mul (g h : V) : D (g * h) = D g * D h := by
  rw [D, LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp, map_mul]; rfl

theorem D_one : D (1 : V) = 1 := by
  rw [D, LinearMap.mulLeft_one, LinearMap.det_id]

theorem D_ne (g : Vˣ) : D g.val ≠ 0 := fun h => by
  have := D_mul g.val g.inv
  rw [g.val_inv, D_one, h, zero_mul] at this
  exact one_ne_zero this

theorem D_cont : Continuous (D : V → ℝ) := by
  let b := Module.finBasis ℝ V
  have h : (D : V → ℝ) = fun g => ((LinearMap.toMatrix b b).toLinearMap ∘ₗ (Algebra.lmul ℝ V).toLinearMap) g |>.det := by
    funext g
    show _ = (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ g)).det
    rw [LinearMap.det_toMatrix]; rfl
  rw [h]
  exact (LinearMap.continuous_of_finiteDimensional _).matrix_det

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Vˣ] [BorelSpace Vˣ]

theorem emb : Topology.IsOpenEmbedding (Units.val : Vˣ → V) :=
  haveI := FiniteDimensional.complete ℝ V
  Units.isOpenEmbedding_val

theorem comap_map (μ : Measure V) [μ.IsAddHaarMeasure] (f : V →ₗ[ℝ] V) (hf : LinearMap.det f ≠ 0) (φ : Vˣ ≃ Vˣ)
    (hφ : Measurable φ) (h : ∀ u, (φ u).val = f u.val) :
    (μ.comap Units.val).map φ = (‖LinearMap.det f‖₊ : ℝ≥0∞)⁻¹ • μ.comap (Units.val : Vˣ → V) := by
  have me : MeasurableEmbedding (Units.val : Vˣ → V) := emb.measurableEmbedding
  have fi : Function.Injective f := (LinearEquiv.ofIsUnitDet (f := f) (v := Module.finBasis ℝ V) (v' := Module.finBasis ℝ V)
    (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hf)).injective
  ext A hA
  have e : Units.val '' (φ ⁻¹' A) = f ⁻¹' (Units.val '' A) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨φ u, hu, h u⟩
    · rintro ⟨a, ha, hx⟩
      refine ⟨φ.symm a, by simpa using ha, fi ?_⟩
      rw [← h, φ.apply_symm_apply, hx]
  rw [map_apply hφ hA, me.comap_apply, e, addHaar_preimage_linearMap μ hf, Measure.smul_apply, me.comap_apply, smul_eq_mul]
  congr 1
  rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm, enorm_eq_nnnorm, nnnorm_inv, ENNReal.coe_inv (by simpa using hf)]

end GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity
