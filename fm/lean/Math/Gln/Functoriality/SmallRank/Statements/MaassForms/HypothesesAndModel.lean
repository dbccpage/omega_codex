import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Main
open NumberField IsDedekindDomain UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
noncomputable section
namespace MaassForm
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison

def RatAsTotallyRealField : TotallyRealSubfield := ⟨⊥, inferInstance, inferInstance⟩

structure MaassDictionary (W : AutomorphicData) : Prop where
  real : ∀ (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ), IsCongruenceSubgroup Γ → IsMaass Γ lam f →
    ∃ (π : W.Cusp RatAsTotallyRealField) (v : TotallyRealFieldInfinitePlace RatAsTotallyRealField) (ε ε' : Bool) (s₁ s₂ : ℂ), W.rank π = 2 ∧
      toRealWeilRep (reP (W.par π) v) = ({(ε, s₁), (ε', s₂)}, 0) ∧ lam = 1 / 4 - ((s₁ - s₂) / 2) ^ 2
  fin : ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) (p : ℕ) (hp : p.Prime) (a : ℂ),
    N ≠ 0 → ¬ p ∣ N → IsMaassCuspFormGamma0 N χ lam f → (∀ z, hecke χ p hp.pos f z = a * f z) →
    ∃ (π : W.Cusp RatAsTotallyRealField) (v : TotallyRealFieldFinitePlace RatAsTotallyRealField), W.rank π = 2 ∧ Dv v p ∧ Unr (W.par π (.inl v)) ∧
      ‖tr (W.par π) v 1‖ = ‖a‖

structure Model where
  W : AutomorphicData
  D : AutomorphicComparison.AutomorphicDictionary W
  W9 : ∀ m : ℕ, AutomorphyLiftingStatement.World m
  J : ℕ → ℕ
  Q : ℕ → ℕ → ℕ
  C9 : ∀ m : ℕ, m.Prime → m ≠ 2 → GaloisComparison.SelfDualFormsDictionary (W9 m) W

section A
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀)
structure CitedTransferInputs : Prop where
  ab : SymplecticTransfer.InputsAB G.ψ G.m
  ext : SymplecticTransfer.InputsExt K.K {v₀} n
  lb : SymplecticTransfer.LBasic G.ψ G.m G.σ0 G.ℒ
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
  xi : XiLow n
  alg : SymplecticTransfer.InHowe n ∧ SymplecticTransfer.InSchurBd n ∧ SymplecticTransfer.InSchurDual n
  ck : SymplecticTransfer.GenericExponentBound G.ψ G.m G.σ0 ∧ SymplecticTransfer.CasselmanShalikaSp G.ψ G.m G.σ0 G.ℒ
  loc : ∀ v : SymplecticTransfer.Pf K.K {v₀}, SymplecticTransfer.IwasawaDecompositionMeasure n v.1 ∧ SymplecticTransfer.LeviBruhatDecomposition v.1 n ∧ SymplecticTransfer.CasselmanCriterionGL v.1 ∧ SymplecticTransfer.CasselmanCriterionLevi v.1 n ∧
    SymplecticTransfer.GindikinKarpelevichConvergence v.1 n ∧ SymplecticTransfer.InvariantIntegralParabolic v.1 n ∧ SymplecticTransfer.InSep n v.1 ∧ SymplecticTransfer.InGen n (G.ψ.loc v) ∧
    SymplecticTransfer.InSupp n (G.ψ.loc v) ∧ SymplecticTransfer.KirillovRestrictionOnto n (G.ψ.loc v) ∧ ∀ 𝔣 : SymplecticTransfer.Fam n v.1, SymplecticTransfer.InAdm 𝔣 ∧
      SymplecticTransfer.KirillovModelInduced 𝔣 (G.ψ.loc v) ∧ SymplecticTransfer.CasselmanShalikaGL 𝔣 (G.ψ.loc v) ∧ SymplecticTransfer.SunFourierJacobiUniqueness (G.M v) 𝔣
  eps : SymplecticTransfer.IsEps G.C G.M G.ε
  gam : SymplecticTransfer.InGamMul G.ψ G.m G.σ0 G.ℒ
  gl : SymplecticTransfer.InSpecL G.l ∧ SymplecticTransfer.InFourier G.ψ G.l ∧ SymplecticTransfer.FlathUniquenessGL G.ψ G.l ∧ SymplecticTransfer.InBddL G.l
  rs : SymplecticTransfer.RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l
  meas : SymplecticTransfer.PeterWeylDensity ∧ SymplecticTransfer.GodementModerateGrowth {v₀} n ∧ SymplecticTransfer.InProdHaar ∧
    ∃ ν E, SymplecticTransfer.IsQ (SymplecticTransfer.ΓG {v₀} n) (SymplecticTransfer.adelicUnipotentRadicalSp (F := K.K) {v₀} (SymplecticTransfer.maximalParabolicWeight n n)) ν E
structure ArguedTransferInputs : Prop where
  geo : SymplecticTransfer.InGeo
  jac : ∀ (v : SymplecticTransfer.Pf K.K {v₀}) (𝔣 : SymplecticTransfer.Fam n v.1), SymplecticTransfer.InJac 𝔣 (G.ψ.loc v)
  bern : ∀ v : SymplecticTransfer.Pf K.K {v₀}, SymplecticTransfer.InBern n v.1
  whR : SymplecticTransfer.WhittakerUniquenessSemilocal G.ψ G.m G.σ0
  eis : SymplecticTransfer.InEis G.ψ G.M G.C G.l G.ε
end A

section nine
open AutomorphyLiftingStatement AutomorphyLiftingStatement.World CharactersWithLocalConditions
variable {m : ℕ} (W : AutomorphyLiftingStatement.World m)
def LocalGaloisRepProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
  P.IsMaximal → IsRep (loc k P) ρ → W.sp l k P ρ →
  ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
def LocalRepAuxiliaryPrimeProperty (Q : ℕ → ℕ) : Prop := ∀ (q : ℕ) [Fact q.Prime] (t : ℕ) (k : Fld) (P : Ideal Zb) ρ ρ' θ,
  t.Prime → t ≡ 1 [MOD m] → Q t < q → orderOf (q : ZMod t) = m → P.IsMaximal → (q : Zb) ∈ P →
  FiniteDimensional ℚ k → Dec P ≤ Gal k → Tame P t θ → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
  Iso (loc k P) (red ρ) (red ρ') → W.pct q k P ρ q θ → W.pct q k P ρ' q θ → W.sim q k P ρ ρ'
structure ArguedGaloisInputs (J : ℕ) (Q : ℕ → ℕ) : Prop where
  l71 : LocalGaloisRepProperty W
  p73 : LocalRepAuxiliaryPrimeProperty W Q
  steinbergDeformation : GaloisComparison.SteinbergDeformationData W
  geom72 : GaloisComparison.TrivialResidualLiftGeometry W
  p92 : GaloisComparison.ResidualImageStructure W J
  p63 : W.UnitaryHeckeAlgebraExists
  lift : W.AutomorphyLiftingAllPrimes ∨ ∃ pcr, W.Odd pcr
structure CitedGaloisInputs (Q : ℕ → ℕ) : Prop where
  ind : IndLift m
  compat : W.GaloisRepCompatibility
  printed : W.AutomorphyTheorems
  loc : LocalGaloisRepProperty W → LocalRepAuxiliaryPrimeProperty W Q → GaloisComparison.SteinbergDeformationData W → GaloisComparison.TrivialResidualLiftGeometry W → GaloisComparison.Local' W Q
end nine

structure CitedTheorems (X : Model) : Prop where
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  A : ∀ K n lam v₀ h1 h2 h3, CitedTransferInputs (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m : ℕ, m.Prime → m ≠ 2 → CitedGaloisInputs (X.W9 m) (X.Q m)

structure AssumedArguments (X : Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  A : ∀ K n lam v₀ h1 h2 h3, ArguedTransferInputs (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m : ℕ, m.Prime → m ≠ 2 → ArguedGaloisInputs (X.W9 m) (X.J m) (X.Q m)

def SelbergRamanujanOfDictionary : Prop := ∀ X : Model, CitedTheorems X → AssumedArguments X → MaassDictionary X.W →
  Selberg ∧ Ramanujan
end MaassForm
