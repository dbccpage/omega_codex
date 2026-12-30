import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityAndGamma
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.GammaOfParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneIsomorphisms
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.ParameterIsomorphism

theorem parIso (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hF : ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty) (hM : ArtinGalois.AdelicMeasuresSpectralDensities.TrMeas) : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.ParIso := by
  intro k _ _ k' L K _ _ hS T r c t S S' hP hP' a ε rr a' ε' rr' hL hL' w σ σ' h h'
  have hu : ∀ x n τ, (rr x n τ).Iso (rr' x n τ) := hT.llc.2.2.2.2.2.1 a ε rr a' ε' rr' hL hL'
  have h'' := finiteParameter_of_reciprocity hu h'
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact iso_zero σ σ'
  obtain ⟨Z⟩ := hF k r hr
  obtain ⟨Sg, x, hw, hX, hX'⟩ := exists_X hP.1 hP.2.1 hP'.1 hP'.2.1 hP.2.2 hP'.2.2 w
  obtain ⟨σ₀, -, -, -, hq⟩ := (hM a ε rr hL k r Z hr Sg w hw).1 S x hX
  exact irr_iso_trans (irr_iso_symm (hq S σ hX h)) (hq S' σ' hX' h'')

end ArtinGaloisProofs.ParameterIsomorphism

theorem ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric.gamPar4_holds : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric.GamPar4 := by
  intro hT hF hTr hM
  exact ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.gamPar2_holds hTr (ArtinGaloisProofs.ParameterIsomorphism.parIso hT hF hM)
