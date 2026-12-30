import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.Riesz
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.PeriodLinearity
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Main
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.InertDistinction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitTestFunctions.DiagonalNormaliser
namespace ArtinSoluble.X.A12.Unr
open MeasureTheory NumberField ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem RieszInertPlace.of_loc {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {G : Glob (maximalRealSubfield k) k} (Q : QL G) {m ω Φ} {φ : RamanujanSelberg.G k (m + 1) → ℂ} {σ}
    (t : Q.Test ω Φ) (loc : ArtinGalois.Aut.Loc Q.w φ σ) (d : Q.Dist σ) : ∃ b, Q.IsInertWhittakerValue (nμ Q m) Φ σ b := by
  obtain ⟨gen, o⟩ := X.Kir.generic_and_ok_of_loc loc
  refine RieszInertPlace.exists_localValue₂ Q ?_ ?_ t gen (o _) d (per_lin_of_loc Q loc) <;> (unfold nμ; split_ifs with h)
  exacts [h.choose_spec.1.2.1, ⟨by simp⟩, h.choose_spec.1.2.2.2, fun _ => Measure.map_zero _]

theorem rieszLocalDistributionExistsInert_of (dist : ArtinGaloisProofs.InertDistinctionMatching.InertDistinctionOfSystemMembers) : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszLocalDistributionExistsInert := by
  intro hy k _ _ k' L K _ _ hS T gc b g n O hn κ Tw e S sy i τ v m h φ σ mem loc
  obtain ⟨-, -, ⟨_, -, -, ⟨-, -, -, t⟩, -⟩, -⟩ := ArtinGaloisProofs.SplitRieszShellFunction.chosen_torus_element_addChar_ne_one S sy i
  obtain ⟨ω, _, t, -⟩ := t v h
  exact RieszInertPlace.of_loc (g.Qi v h) t loc (dist hy k k' L K hS T gc b g n O hn κ Tw e S sy v m h i τ φ σ mem loc)

end ArtinSoluble.X.A12.Unr
