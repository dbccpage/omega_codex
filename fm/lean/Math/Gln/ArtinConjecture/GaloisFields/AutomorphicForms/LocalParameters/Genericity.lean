import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.GenericComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.GenericParameter
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric.parGen6_holds : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric.ParGen6 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric.ParGen6
  intro hSubgroupTreeOfCharts hNP hM hF hE hT k _ _ k' L K _ _ hS T r c t S hpt a ε rr hL w
  have hG : ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.GenPt := by
    intro k _ _ k' L K _ _ hS T r c t S hpt a ε rr hL w σ hσ
    obtain ⟨hsum, hrk, hev⟩ := hpt
    exact ⟨ArtinGaloisProofs.ParameterGenericity.gen_pt hM hF hsum hrk (hev.mono fun v hv => hv.2.imp fun b hb => hb.1)
        a ε rr hL w σ hσ,
      hE hSubgroupTreeOfCharts hNP k k' L K hS T r c t S ⟨hsum, hrk, hev⟩ a ε rr hL w σ hσ⟩
  exact ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.parGen2_holds hG hT k k' L K hS T r c t S hpt a ε rr hL w
