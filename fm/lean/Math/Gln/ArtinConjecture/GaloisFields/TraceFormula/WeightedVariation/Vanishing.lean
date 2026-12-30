import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.TruncatedTestFunction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SingleSlice
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

variable {k : Fld} [NumberField k] [IsCMField k]

theorem hecke_fold_zero {r : ℕ} (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons, ih]
    funext g
    simp [RamanujanSelberg.hecke]

theorem der_zero {r : ℕ} (l : List (LieAlgebraBasisIndex k r)) : der l (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold der at ih ⊢
    simp only [List.foldr_cons, ih]
    funext g
    simp [RamanujanSelberg.lie]

theorem vanish_holds : ArtinGaloisProofs.a12_l4n.Vanish := by
  intro ha k _ _ k' L K _ _ hS T r Zf hr Sg ν d s hU hH hSM
  obtain ⟨j, C, hj⟩ := ha _ r Zf hr
  have hsob : Zf.Sob j 0 0 := by
    intro l hl
    rw [der_zero]
    refine ⟨continuous_const, by simp, fun _ a g => ?_⟩
    simpa using differentiableAt_const (c := (0 : ℂ)) (x := (0 : ℝ))
  have hlev : Lev 1 (0 : RamanujanSelberg.G k r → ℂ) := fun _ _ _ _ => rfl
  obtain ⟨-, huniq⟩ := hj Sg 0 1 0 hU hH one_pos hlev le_rfl hsob
  have hz : Zf.IsWhittakerSpectralMeasure Sg 0 (0 : Measure (ArtinGalois.Pair.Dat k)) 0 := by
    refine ⟨inferInstance, measurable_const, fun _ => by simp, by simp, fun l _ => ⟨integrable_zero_measure, ?_⟩⟩
    rw [hecke_fold_zero]
    simp [Fix.WhittakerCoefficientAt]
  have hmd : Measurable d := hSM.2.1
  haveI : IsFiniteMeasure ν := hSM.1
  have hFm : Measurable fun x => tf (m := 0) 1 (d x) := by
    have h2 : Measurable fun x => starRingEnd ℂ (d x) := Complex.continuous_conj.measurable.comp hmd
    have h3 : Measurable fun x => ((‖d x‖ : ℝ) : ℂ) := Complex.measurable_ofReal.comp hmd.norm
    exact measurable_const.mul (h2.div h3)
  have h1 := huniq ν d 0 0 hSM hz (fun x => tf (m := 0) 1 (d x)) hFm ⟨1, fun x => norm_truncatedTestFunction _ _ zero_le_one⟩
  simp only [truncatedTestFunction_mul, one_mul, integral_zero_measure, integral_ofReal] at h1
  have h1' : ∫ x, ‖d x‖ ∂ν = 0 := by exact_mod_cast h1
  have hint : Integrable (fun x => ‖d x‖) ν :=
    Integrable.of_bound hmd.norm.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hSM.2.2.1 x)
  have hae : (fun x => ‖d x‖) =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg _) hint).mp h1'
  rw [lintegral_congr_ae (g := 0) ?_]
  · simp
  · filter_upwards [hae] with x hx
    have : d x = 0 := by simpa using hx
    simp [this]

end ArtinGaloisProofs.a12_l4n
