import Gln.Functoriality.SmallRank.Statements.MaassForms.GL2Theorem
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
namespace MaassForm.SelbergRamanujanHypotheses
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison SymplecticTransfer WhittakerFunctionals
section A
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀)
structure PrintedTransferHypotheses : Prop where
  real : InXi' n ∧ InKFin n ∧ HarishChandraDiscreteSeriesCusp n ∧ XiLow n
  glob : InVol G.m ∧ InSpec G.m ∧ E2Siegel K.K {v₀} ∧ FlathLocalFactorGL K.K {v₀} n ∧ InSpecL' G.l ∧
    InFourier G.ψ G.l ∧ IsEps G.C G.M G.ε ∧ EisensteinContinuation.D.InAdmL G.l
  loc : E6Satake K.K n ∧ SphericalWhittakerProperties K.K n ∧ GenericAtAllFinitePlaces K.K n ∧ ∀ v : Pf K.K {v₀},
    CasselmanCriterionGL v.1 ∧ CasselmanCriterionLevi v.1 n ∧ InIrrAdm v.1 ∧
    ∀ 𝔣 : SymplecticTransfer.Fam n v.1, CasselmanShalikaGL 𝔣 (G.ψ.loc v) ∧ SunFourierJacobiUniqueness (G.M v) 𝔣
  fac : LBasic G.ψ G.m G.σ0 G.ℒ ∧ InGamMul G.ψ G.m G.σ0 G.ℒ
structure AuxiliaryAutomorphicHypotheses : Prop where
  bdd : InCuspBdd G.m ∧ InBddL G.l
  flath : FlathFactorizationSp G.ψ G.m ∧ E4Spec K.K {v₀} n ∧ FlathUniquenessGL G.ψ G.l ∧ FlathFactorisation G.ψ G.m G.σ0
  wh : WhittakerUniqueness G.ψ n ∧ WhittakerFactorisation G.ψ G.m G.σ0
  ck : GenericExponentBound G.ψ G.m G.σ0 ∧ CasselmanShalikaSp G.ψ G.m G.σ0 G.ℒ
  bern : ∀ v : Pf K.K {v₀}, BernsteinCentreOfBlock n v.1 ∧ InSupp n (G.ψ.loc v)
  rs : RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
end A
structure CitedFacts (X : ExplicitHypotheses.Model) : Prop where
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  A : ∀ K n lam v₀ h1 h2 h3, PrintedTransferHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m h h2, ExplicitHypotheses.CitedGaloisHypotheses (X.W9 m h h2)
  gl2 : (∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}) ∧ (∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}) ∧ SquareIntegrableParameterBounded X.D.R
structure Assembled (X : ExplicitHypotheses.Model) : Prop where
  A : ∀ K n lam v₀ h1 h2 h3, AuxiliaryAutomorphicHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  gl2 : (∀ v₀, GL2CuspidalSpectrumDiscrete RatAsTotallyRealField.K {v₀}) ∧ (∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}) ∧ RealVec X.D
structure AssumedArguments (X : ExplicitHypotheses.Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  nine : ∀ m h h2, ExplicitHypotheses.ArguedGaloisHypotheses (X.W9 m h h2) (X.J m) (X.Q m)
def SelbergRamanujanOfHypotheses : Prop := ∀ X : ExplicitHypotheses.Model, CitedFacts X → Assembled X → AssumedArguments X →
  Selberg ∧ Ramanujan
end MaassForm.SelbergRamanujanHypotheses
