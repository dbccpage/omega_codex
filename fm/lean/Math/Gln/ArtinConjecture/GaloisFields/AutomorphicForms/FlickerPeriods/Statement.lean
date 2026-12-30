import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ConjugateSelfDual
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces

def XBr : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ →
    (∀ u : (RamanujanSelberg.Ad k)ˣ, c u.val = u.val → ∀ x, f.φ (RamanujanSelberg.blockScalarDiagonal f.n u * x) = f.φ x) →
    (∃ y, ArtinGalois.AutomorphicHeckeAnalysis.Cd.Per c f.n fun x => f.φ (x * y)) →
    ∃ (E : CMBaseChange.Emb (maximalRealSubfield k) k) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)), AutomorphicRepresentationsGL.Cen π.1 0 ∧ CyclicBaseChange.A.Per E π ∧
      ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α ∧ RamanujanSelberg.Sat w f.φ (AutomorphicRepresentationsGL.ms α)

def XSm : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k), ArtinGalois.Aut.Sph f.φ →
    (∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w f.φ a ∧ ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w ≠ w' → RamanujanSelberg.Sat w' f.φ (a.map (·⁻¹))) →
    UnitaryTraceFormula.ConjSelfDual f

end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces
