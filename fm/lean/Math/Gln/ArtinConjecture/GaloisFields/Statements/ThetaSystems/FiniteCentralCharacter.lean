import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def FiniteCentralCharacterProperty : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (f : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ArtinGalois.Aut.Polarised f → Odd f.n → ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∀ g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g) = f.φ g
def FiniteCentralCharacterOfInputs : Prop := In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.GlobalClassFieldTheory₂ → ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm → ArtinGalois.LocalGlobalCompatibilityInputs.CompOne → ArtinGalois.BaseChangeIntermediate.NearPar → ConjStd → CenInf → FiniteCentralCharacterProperty
def UShape : Prop := FiniteCentralCharacterProperty → ConjStd → ArtinGalois.SliceCentralCharacter.GlEx → MShape
end ArtinGalois.BaseChangeLemmaOfInputs
