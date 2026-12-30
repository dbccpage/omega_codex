import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.RankBound
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ExactBaseChange
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
def EllLoc : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (e : ℕ) (w : RamanujanSelberg.Pl k)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n), ArtinGalois.Aut.Sph f.φ → ArtinGalois.FieldTowers.Elliptic e w f → ArtinGalois.Aut.Loc w f.φ σ → ArtinGalois.EllipticPrimeRank.Ell e σ
def EntRankArithB : Prop := ArtinGalois.InducedOftenGood.BCExact → EllLoc → EntRankArith
def EllLocN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → EllLoc
end ArtinGalois.EntirenessBoundedConductor
