import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.RootsAtPoint
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots
open DworkFamily.St

def DualRootsB : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (π : ArtinGalois.PW.Form k) (w : RamanujanSelberg.Pl k)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.out.1.n, ArtinGalois.Aut.Loc w π.out.1.φ σ →
  ∀ Vd : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.out.1.n, (rr (LocalCorrespondence.lf w) π.out.1.n σ).IsDual Vd →
  ∀ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ X : ℂ,
    LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy =
      ((ArtinGalois.PW.roots (ArtinGalois.PW.conjugateDualForm π).out.1 (ArtinGalois.PW.conjOf w)).map fun α => 1 - α * X).prod

def RootsPt3 : Prop := LocalCorrespondence.LLC → ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.TopN2.X2 → DualRootsB → ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootsPt

end ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots
