import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.DensityFactor
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional
open DworkFamily.St

def StarLocB : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (π : ArtinGalois.PW.Form k) (w : RamanujanSelberg.Pl k)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.out.1.n), ArtinGalois.Aut.Loc w π.out.1.φ σ →
  ∃ h : (ArtinGalois.PW.conjugateDualForm π).out.1.n = π.out.1.n,
    (∃ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (ArtinGalois.PW.conjugateDualForm π).out.1.n,
      ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) (ArtinGalois.PW.conjugateDualForm π).out.1.φ σ') ∧
    ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (ArtinGalois.PW.conjugateDualForm π).out.1.n,
      ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) (ArtinGalois.PW.conjugateDualForm π).out.1.φ σ' →
      ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.out.1.n, σ.IsDual τ ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport (h ▸ σ') τ

def DualRootsB2 : Prop := LocalCorrespondence.LLC → ArtinGalois.TopN2.X2 → ArtinGalois.LocalGlobalInputs.Lent2 → StarLocB → ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.DualRootsB

end ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional
