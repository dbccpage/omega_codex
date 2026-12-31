import Gln.ArtinConjecture.GaloisFields.Statements.Volumes.AdelicTopology
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.ProductFormulaCover
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteDetLocallyConstant
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def df (x : RamanujanSelberg.G k r) : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k := (x.val).det.2

theorem df_cont : Continuous (df (k := k) (r := r)) := by
  have h : Continuous fun x : RamanujanSelberg.G k r => x.val := Units.continuous_val
  exact continuous_snd.comp h.matrix_det

theorem df_mul (x y : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : df (x * y) w = df x w * df y w := by
  unfold df
  rw [Units.val_mul, Matrix.det_mul]
  rfl

theorem df_one (w : RamanujanSelberg.Pl k) : df (1 : RamanujanSelberg.G k r) w = 1 := by
  unfold df
  rw [Units.val_one, Matrix.det_one]
  rfl

theorem int_open : IsOpen {x : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ w, x w ∈ w.adicCompletionIntegers k} :=
  RestrictedProduct.isOpen_forall_mem fun w => Valued.isOpen_integer _

theorem eventually_avf_eq (a : RamanujanSelberg.G k r) : ∀ᶠ x in 𝓝 a, ∀ w, localAbsDet x w = localAbsDet a w := by
  have hc1 : Continuous fun x : RamanujanSelberg.G k r => df (a⁻¹ * x) := df_cont.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun x : RamanujanSelberg.G k r => df (x⁻¹ * a) := df_cont.comp (continuous_inv.mul continuous_const)
  have h1 : ∀ᶠ x in 𝓝 a, ∀ w, df (a⁻¹ * x) w ∈ w.adicCompletionIntegers k :=
    (int_open.preimage hc1).mem_nhds fun w => by
      show df (a⁻¹ * a) w ∈ _
      rw [inv_mul_cancel, df_one]; exact one_mem _
  have h2 : ∀ᶠ x in 𝓝 a, ∀ w, df (x⁻¹ * a) w ∈ w.adicCompletionIntegers k :=
    (int_open.preimage hc2).mem_nhds fun w => by
      show df (a⁻¹ * a) w ∈ _
      rw [inv_mul_cancel, df_one]; exact one_mem _
  filter_upwards [h1, h2] with x e1 e2 w
  have a1 := ArtinGaloisProofs.SliceSumConvergence.norm_le_one_int (e1 w)
  have a2 := ArtinGaloisProofs.SliceSumConvergence.norm_le_one_int (e2 w)
  have e : df (a⁻¹ * x) w * df (x⁻¹ * a) w = 1 := by
    rw [← df_mul, show a⁻¹ * x * (x⁻¹ * a) = 1 by group, df_one]
  have a3 : ‖df (a⁻¹ * x) w‖ * ‖df (x⁻¹ * a) w‖ = 1 := by rw [← norm_mul, e, norm_one]
  have h : ‖df (a⁻¹ * x) w‖ = 1 := by
    nlinarith [norm_nonneg (df (a⁻¹ * x) w), norm_nonneg (df (x⁻¹ * a) w)]
  rw [ArtinGaloisProofs.SliceSumConvergence.localAbsDet_eq_norm_det, ArtinGaloisProofs.SliceSumConvergence.localAbsDet_eq_norm_det]
  show ‖df x w‖ = ‖df a w‖
  conv_lhs => rw [show x = a * (a⁻¹ * x) by group, df_mul, norm_mul, h, mul_one]

theorem eventually_cnd_iff (t : ValuationSlice k) (a : RamanujanSelberg.G k r) : ∀ᶠ x in 𝓝 a, (cnd t x ↔ cnd t a) := by
  filter_upwards [eventually_avf_eq a] with x hx
  unfold cnd avF
  simp only [hx]

theorem eventually_finiteAbsDet_eq (a : RamanujanSelberg.G k r) : ∀ᶠ x in 𝓝 a, abF x = abF a := by
  filter_upwards [eventually_avf_eq a] with x hx
  unfold abF
  simp only [hx]

end ArtinGaloisProofs.FiniteDetLocallyConstant

theorem ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.finitePartLocallyConstant_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.FinitePartLocallyConstant := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.FinitePartLocallyConstant
  intro k _ _ r
  refine ⟨fun t => ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro a ha
    filter_upwards [ArtinGaloisProofs.FiniteDetLocallyConstant.eventually_cnd_iff t a] with x hx using fun h => ha (hx.1 h)
  · rw [isOpen_iff_mem_nhds]
    intro a ha
    filter_upwards [ArtinGaloisProofs.FiniteDetLocallyConstant.eventually_cnd_iff t a] with x hx using hx.2 ha
  · exact ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ArtinGaloisProofs.FiniteDetLocallyConstant.eventually_finiteAbsDet_eq a).continuous
