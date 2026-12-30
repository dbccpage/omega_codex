import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
namespace TensorProductLifting
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison SymplecticTransfer WhittakerFunctionals MaassForm
section A
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀)
structure AnalyticHypotheses : Prop where
  real : InXi' n ∧ InKFin n ∧ HarishChandraDiscreteSeriesCusp n ∧ XiLow n
  glob : InVol G.m ∧ InSpec G.m ∧ E2Siegel K.K {v₀} ∧ FlathLocalFactorGL K.K {v₀} n ∧ InSpecL' G.l ∧
    InFourier G.ψ G.l ∧ IsEps G.C G.M G.ε
  loc : E6Satake K.K n ∧ SphericalWhittakerProperties K.K n ∧ GenericAtAllFinitePlaces K.K n ∧ ∀ v : Pf K.K {v₀},
    CasselmanCriterionGL v.1 ∧ CasselmanCriterionLevi v.1 n ∧ InIrrAdm v.1 ∧
    ∀ 𝔣 : SymplecticTransfer.Fam n v.1, CasselmanShalikaGL 𝔣 (G.ψ.loc v) ∧ SunFourierJacobiUniqueness (G.M v) 𝔣
  fac : LBasic G.ψ G.m G.σ0 G.ℒ ∧ InGamMul G.ψ G.m G.σ0 G.ℒ
end A
structure Model extends ExplicitHypotheses.Model where
  X : ∀ (m : ℕ) (h : m.Prime) (h2 : m ≠ 2), Ext (W9 m h h2)
structure StandardTheorems (X : Model) : Prop where
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  A : ∀ K n lam v₀ h1 h2 h3, AnalyticHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m h h2, ExplicitHypotheses.CitedGaloisHypotheses (X.W9 m h h2)
  nineT : ∀ m h h2, LiftingLiteratureInputs (X.W9 m h h2) (X.X m h h2)
  gl2 : (∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}) ∧ (∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}) ∧ SquareIntegrableParameterBounded X.D.R
structure AssumedArguments (X : Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  nine : ∀ m h h2, LiftingAssumptions (X.W9 m h h2) (X.X m h h2) (X.J m)
end TensorProductLifting
