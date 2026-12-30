import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing RankTwoModularityLifting
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
def Lru (l : ℕ) (K : Fld) : Prop :=
  11 < l ∧ UnramIn l K ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P
def PatchingIharaAvoidanceFiniteness : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (Y : PolarisedDeformation.TameTypeData l 2) (ρb : Rep 2 (kl l)) (T : Finset (Ideal Zb)) (E : Cf l)
  (d : ℕ) (M₀ : Bool → PolarisedDeformation.HeckeModule E (Gal K) 2 (Fin d → OE E)), Lru l K → Y.Ok K ∅ ρb → (∀ P ∈ Y.T, ∀ j, Y.n P j = 1) →
  Y.T ⊆ T → (∀ P ∈ T, P ∈ Y.U K ∨ (l : Zb) ∈ P) → RankTwoModularityLifting.LI.Res (PolarisedDeformation.kp K) K T E ρb → PolarisedDeformation.IsAdequateWithEigenvalues K E ρb →
  (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) → (∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E) → PolarisedDeformation.Sys (PolarisedDeformation.kp K) K T ρb (Y.S K) M₀ →
  (∀ σ, PolarisedDeformation.GPt (PolarisedDeformation.kp K) K T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K true P σ) →
    ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ true).r z))) ∧
  ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), PolarisedDeformation.PolarisedTaylorWilesLift (PolarisedDeformation.kp K) K T ρb (PolarisedDeformation.TaylorWilesData₂.nil E) A r →
    (∀ P ∈ T, PolarisedDeformation.Lim (loc K P) ρb A r (Y.S K true P)) → ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i)
def CoreUOf : Prop := FontaineLaffailleIrreducibleUnramified → PatchingIharaAvoidanceFiniteness
def UnramifiedLiftingFiniteness : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒰 : DefiniteUnitaryDatum₂ 2 K)
  (r : 𝒰.X → Rep 2 (Ol l)) (Q : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep 2 (Ol l)) (x₀ : 𝒰.X), PolarisedDeformation.CM (PolarisedDeformation.kp K) K → Lru l K →
  IsGal 𝒰 ι r → Cris 𝒰 r (red R) → PolarisedDeformation.Big K (red R) → Triv Q (red R) → 𝒰.OccursAtLevel₃ Q (iwahoriLevelType K 2) 1 x₀ → HasSameResidualTraces K (red R) (r x₀) →
  IsRep (Gal K) R → PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P' P) → Unram K P R) →
  (Tgt Q R → ∃ x, 𝒰.OccursAtLevel₃ Q (iwahoriLevelType K 2) 1 x ∧ AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (r x))) ∧
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (A : CompleteNoetherianLocalAlgebra E) (s : Rep 2 A.R),
    IsLift E (Gal K) (red R) (maximalIdeal A.R) s → PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (fun g => algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g)) s →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P' P) → Unram K P s) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Lim (loc K P) (red R) A s (TameTaylorWilesSystems.Box 2 1 K P)) →
    (∀ w ∈ Q, ∀ P, Ov w P → PolarisedDeformation.Lim (loc K P) (red R) A s (KhareWintenbergerLifts.Uni K P)) →
    ∀ g ∈ Gal K, IsIntegral (OE E) (s g).val.trace
def UnramifiedLiftingImplication : Prop := PatchingIharaAvoidanceFiniteness → UnramifiedLiftingFiniteness
def UnitaryTwoGaloisRepresentations : Prop := ∀ d : HilbertGaloisRepresentation.A.CMQuaternionData, IsChainCMExtension d.F d.K → ∃ 𝒟 : RankTwoUnitaryDatum d.Q d.C, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), 2 < l →
  EllipticTateModule.SplC l d.E₀ → ∃ r : 𝒟.uc.X → Rep 2 (Ol l), IsGal 𝒟.uc ι r ∧ Det 𝒟.uc ι r ∧ ∀ ρb : Rep 2 (kl l), PolarisedDeformation.Big d.K ρb →
    (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) → Cris 𝒟.uc r ρb
def UGalUOf : Prop := CrystallineLocalComponents.In → UnitaryTwoGaloisRepresentations
structure Pass : Prop where
  qd : QDec
  d1 : T.D1
  d2 : T.D2
  u1 : T.U1
  u2 : T.U2'
  u3 : T.U3
  u4 : T.U4
  pk : T.Pick
  cg : T.CgOf
  ne : T.BigNotEisensteinNotInduced
  gl : BaseChangeAndInduction.Glob
  cc : TotallyRealModularity.CentralCharacterFromSatake
  ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer
  gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer
  one : QuaternionJacquetLanglands.One
  ex : QuaternionJacquetLanglands.ExQ
def Lift1Of : Prop := UnramifiedLiftingFiniteness → UnitaryTwoGaloisRepresentations → Pass → UnramifiedLiftingStep
def FinUOf : Prop := UnramifiedLiftingFiniteness → UnitaryTwoGaloisRepresentations → Pass → KhareWintenbergerLifts.T.FinitenessInCharacteristicL
end TotallyRealModularity.FontaineLaffaille
