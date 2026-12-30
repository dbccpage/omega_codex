import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (r : ℕ)
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)

def Psi : (g.Qs v h).x.G r × (g.Qs v h).x.G r ≃* GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r where
  toFun p := splitPlacePoint g v h e p.1 p.2
  invFun y := (y (i1 g v h), Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h)))
  left_inv p := by
    obtain ⟨a, c⟩ := p
    simp only [splitEmbed_apply_fst, splitEmbed_apply_snd, map_map_e]
  right_inv y := by
    funext t
    rcases cases_T g v h t with rfl | rfl
    · exact splitEmbed_apply_fst g v h e _ _
    · exact (splitEmbed_apply_snd g v h e _ _).trans (map_map_e' g v h e _)
  map_mul' p q := by
    funext t
    rcases cases_T g v h t with rfl | rfl
    · exact (splitEmbed_apply_fst g v h e _ _).trans (congrArg₂ (· * ·) (splitEmbed_apply_fst g v h e _ _).symm (splitEmbed_apply_fst g v h e _ _).symm)
    · exact ((splitEmbed_apply_snd g v h e _ _).trans (map_mul _ _ _)).trans
        (congrArg₂ (· * ·) (splitEmbed_apply_snd g v h e _ _).symm (splitEmbed_apply_snd g v h e _ _).symm)

theorem Psi_apply (p : (g.Qs v h).x.G r × (g.Qs v h).x.G r) : Psi g v h r e p = splitPlacePoint g v h e p.1 p.2 := rfl

theorem Psi_cont (he : Continuous e) (hes : Continuous e.symm) : Continuous (Psi g v h r e) := by
  refine continuous_pi fun t => ?_
  rcases cases_T g v h t with rfl | rfl
  · simp only [Psi_apply, splitEmbed_apply_fst]; exact continuous_fst
  · simp only [Psi_apply, splitEmbed_apply_snd]
    exact (cont_map (r := r) e.symm.toRingHom hes).comp continuous_snd

theorem Psi_symm_cont (he : Continuous e) (hes : Continuous e.symm) : Continuous (Psi g v h r e).symm :=
  (continuous_apply (i1 g v h)).prodMk ((cont_map (r := r) e.toRingHom he).comp (continuous_apply (i2 g v h)))

def SplitContinuousMulEquiv (he : Continuous e) (hes : Continuous e.symm) :
    (g.Qs v h).x.G r × (g.Qs v h).x.G r ≃ₜ* GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r :=
  { Psi g v h r e with
    continuous_toFun := Psi_cont g v h r e he hes
    continuous_invFun := Psi_symm_cont g v h r e he hes }

instance borelGT : BorelSpace (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) := ⟨rfl⟩

theorem haar_map (he : Continuous e) (hes : Continuous e.symm) (μ₀ : Measure ((g.Qs v h).x.G r)) [μ₀.IsHaarMeasure] :
    ((μ₀.prod μ₀).map (SplitContinuousMulEquiv g v h r e he hes)).IsHaarMeasure := by
  have : SFinite μ₀ := inferInstance
  have : (μ₀.prod μ₀).IsHaarMeasure := Measure.prod.instIsHaarMeasure μ₀ μ₀
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

theorem right_map (he : Continuous e) (hes : Continuous e.symm) (μ₀ : Measure ((g.Qs v h).x.G r)) [μ₀.IsHaarMeasure] :
    ((μ₀.prod μ₀).map (SplitContinuousMulEquiv g v h r e he hes)).IsMulRightInvariant := by
  have : μ₀.IsMulRightInvariant := SymplecticTransfer.haar_right_GL μ₀
  have : (μ₀.prod μ₀).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  set Ψ := SplitContinuousMulEquiv g v h r e he hes
  have hm : Measurable Ψ := Ψ.continuous.measurable
  refine ⟨fun y => ?_⟩
  rw [Measure.map_map (measurable_mul_const y) hm]
  have hc : (· * y) ∘ Ψ = Ψ ∘ (· * Ψ.symm y) := by
    funext p; simp [map_mul]
  rw [hc, ← Measure.map_map hm (measurable_mul_const _), map_mul_right_eq_self]

theorem int_map (he : Continuous e) (hes : Continuous e.symm) (μ₀ : Measure ((g.Qs v h).x.G r))
    (φ : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) :
    ∫ y, φ y ∂((μ₀.prod μ₀).map (SplitContinuousMulEquiv g v h r e he hes)) = ∫ p, φ (splitPlacePoint g v h e p.1 p.2) ∂(μ₀.prod μ₀) :=
  (SplitContinuousMulEquiv g v h r e he hes).toHomeomorph.measurableEmbedding.integral_map φ

end glob
end ArtinGaloisProofs.SplitLocalGlobalComparison
