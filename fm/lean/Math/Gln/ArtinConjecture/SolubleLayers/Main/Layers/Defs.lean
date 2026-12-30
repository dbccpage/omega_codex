import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Implications
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable {F : Type} [Field F] [NumberField F]

structure In : Prop where
  lent : ArtinGalois.AutomorphicParameterComparison.Lent
  lent2 : ArtinGalois.LocalGlobalInputs.Lent2
  main : ArtinGalois.LocalGlobalCompatibilityInputs.Main
  loc : ArtinGalois.DeligneLocalConstants.Loc
  base : Base
  ops : Ops

def IsTemperedAtInfinity (φ : Fam F) : Prop := (∀ w hw, ∀ c ∈ φ.re w hw, c.2 = 0) ∧ ∀ w hw, ∀ c ∈ φ.co w hw, c.2.re = 0

variable (F)
def TemperedOfBoundedAbovePrime (p : RamanujanSelberg.Pl ℚ) : Prop := AllL fun _ _ r => ∀ (σ : RamanujanSelberg.Form F) (φ : Fam F), OfForm r σ φ →
  (∀ w : RamanujanSelberg.Pl F, w.under (𝓞 ℚ) = p → Bdd (φ.fin w)) → IsTemperedAtInfinity φ

def Step : Prop := AllL fun _ _ r => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsGalois F K → (Module.finrank F K).Prime →
  ∀ (σ : RamanujanSelberg.Form F) (φ : Fam F) (θ : Fam K), OfForm r σ φ → Res φ θ → ∃ A X, IsSum A ∧ OfSum r A X ∧ (IsTemperedAtInfinity X → IsTemperedAtInfinity φ) ∧
    ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → w.asIdeal.inertiaDeg (𝓞 F) = 1 → (X.fin w).tr = (θ.fin w).tr

end ArtinSoluble.Main.Wide
