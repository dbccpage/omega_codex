import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual HasArithmeticProgressionWeights apM)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphicTensorProduct (Isob CF cf WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI isobaricInfinitesimalCharacter)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity.G
def IntersectionSolubleTotallyReal : Prop := ∀ (l : ℕ) [Fact l.Prime] (F T L X : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 7 ≤ l → TR F → SolStep F T →
  FiniteDimensional ℚ L → FiniteDimensional ℚ X → GalOver F L → GalOver F X → IsOpenKernelHom (Gal F) ρb → HasLargeImage₂ (Gal F) ρb k₀ Y →
  HasLargeImage₂ (Gal L) ρb k₀ Y → (∀ g ∈ Gal T, ρb g = 1 → ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal X) →
  (∀ c, IsComplexConjugation₄ c → ∃ h ∈ Gal L, h⁻¹ * c ∈ Gal X) → ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ L ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def PotAutomorphyPrimeFieldImplication : Prop := EllipticTateModule.T.TwistedModularCurvePoint → ModularityTotallyRealSubfields → LgK → IntersectionSolubleTotallyReal → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → BcX → CuspCM → ResidualPotentialAutomorphy 6 entriesInPrimeField
def InfinitesimalCharWeakBaseChange : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k →
  TotallyRealFunctoriality.IsTotallyRealOrCM₂ K → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ : K →+* ℂ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (AutomorphicRepresentationsGL.incl h))
def BcU : Prop := ∀ (k K : Fld) [NumberField k] [IsTotallyReal k] [NumberField K] [IsCMField K] (h : k ≤ K)
  (π : Cusp k (Fin 2)), π.Unitary → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ WBC h {cf π two_pos} A ∧
    ∀ P hP, Sph π P → loc k P ≤ Gal K → AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)
def TwoCharactersParallelWeight : Prop := ∀ (l u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (A : Isob K), Odd u →
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 → (∀ φ, isobaricInfinitesimalCharacter A φ = apM 2 u) → (∃ π : Cusp K (Fin 2), A = {cf π two_pos}) ∨
    ∃ r : Rep 2 (Ol l), IsRep (Gal K) r ∧ (∀ g ∈ Gal K, (r g).val 0 1 = 0 ∧ (r g).val 1 0 = 0) ∧ ∀ P hP, (l : Zb) ∉ P →
      AutomorphicTensorProduct.SphI A (pt K P hP).v → UnramifiedWithFrobeniusCharpoly ι K P r (hs (GaloisComparison.qq K P) (sI A P hP))
def CuspidalityParallelWeight : Prop := ∀ (l u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (A : Isob K)
  (R : Rep 2 (Ol l)), Odd u → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 → (∀ φ, isobaricInfinitesimalCharacter A φ = apM 2 u) → IsRep (Gal K) R →
  Irr (Gal K) (red R) → AlmostAllDegreeOnePlaces K (fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI A P hP))) →
  ∃ π : Cusp K (Fin 2), A = {cf π two_pos}
def ExistsConjugateTwistingCharacter : Prop := ∀ (F : Fld) [NumberField F] (d : HilbertGaloisRepresentation.A.CMQuaternionData) (h : F ≤ d.K) (ω : Hecke F) (P : Ideal Zb) (hP : P.IsMaximal),
  F ≤ d.F → (∀ x, ω.χ (x, 1) = 1) → loc F P ≤ Gal d.K → ∃ χ : Hecke d.K, (∀ x, χ.χ (x, 1) = 1) ∧
    (∀ᶠ w in cofinite, χ.loc w (SymplecticTransfer.unif w) * χ.loc (AutomorphicTensorProduct.cv w) (SymplecticTransfer.unif (AutomorphicTensorProduct.cv w)) *
      ω.loc (AutomorphicTensorProduct.und h w) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h w)) ^ AutomorphicTensorProduct.fd h w = 1) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc (pt d.K P hP).v)
def GaloisRepOverCMParallelWeight : Prop := ∀ (u : ℕ) (F : Fld) [NumberField F] [IsTotallyReal F] (d : HilbertGaloisRepresentation.A.CMQuaternionData) (π : Cusp F (Fin 2)) (l : ℕ)
  [Fact l.Prime] (ι : Ql l ≃+* ℂ), Odd u → F ≤ d.F → IsUnitaryParallelWeight u π → ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Dec P ⊓ Gal F ≤ Gal d.K → Sph π P →
      UnramifiedWithFrobeniusCharpoly ι d.K P r (hp2 π P hP)
def LocUOf : Prop := AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → ExistsConjugateTwistingCharacter → InfinitesimalCharWeakBaseChange → BcU → TwoCharactersParallelWeight → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → GaloisRepOverCMParallelWeight
def GaloisRepParallelEvenWeight : Prop := ∀ (u : ℕ) (F : Fld) [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), Odd u → IsUnitaryParallelWeight u π → ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧
    ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def GalUOf : Prop := HilbertGaloisRepresentation.PatchG → HilbertGaloisRepresentation.SplitCMFieldFamilyExists → GaloisRepOverCMParallelWeight → GaloisRepParallelEvenWeight
def IsTemperedCuspidalWitness {K : Fld} [NumberField K] (F : Fld) [NumberField F] (s : Pl F → Multiset ℂ) (π : Cusp K (Fin 2)) : Prop :=
  π.Unitary ∧ IsTemperedAlmostEverywhere₃ {cf π two_pos} ∧ AlmostAllDegreeOnePlaces K (SphericalWithParameterAt F s π)
def CommonInductionMember : Prop := ∀ (F K₁ K₂ K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K₁] [IsCMField K₁] [NumberField K₂]
  [IsCMField K₂] [NumberField K] [IsCMField K] (s : Pl F → Multiset ℂ) (g₁ : GalOver F K₁) (g₂ : GalOver F K₂)
  (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)) (π : Cusp K (Fin 2)), K = K₁ ⊔ K₂ → LinearlyDisjointFromGalois F K₂ K₁ →
  IsTemperedCuspidalWitness F s π₁ → IsTemperedCuspidalWitness F s π₂ → IsTemperedCuspidalWitness F s π → ∃ ρ : Cusp F (Fin 2), ρ.Unitary ∧
    WBC g₁.1 {cf ρ two_pos} {cf π₁ two_pos} ∧ WBC g₂.1 {cf ρ two_pos} {cf π₂ two_pos}
def CommonInductionMemberImplication : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → CommonInductionMember
def DisjointCMDescent : Prop := ∀ (l u : ℕ) [Fact l.Prime] (B L₁ L₂ : Fld) [NumberField B] [NumberField L₁] [IsCMField L₁] [NumberField L₂]
  [IsCMField L₂] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π₁ : Cusp L₁ (Fin 2)) (π₂ : Cusp L₂ (Fin 2)), Odd u → TR B →
  GalOver B L₁ → GalOver B L₂ → LinearlyDisjointFromGalois B L₂ L₁ → IsRep (Gal B) R → AutomorphyLifting.UnrAe B R →
  (∀ g ∈ Gal B, eps l g * (gen R g).val.det = 1) → Irr (Gal (L₁ ⊔ L₂)) (red R) → π₁.Unitary → π₂.Unitary →
  HasArithmeticProgressionWeights π₁ u → HasArithmeticProgressionWeights π₂ u → AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf 2) R → AutomorphyLifting.E.IsAttachedHalfExponent π₂ ι (AutomorphyLifting.E.hf 2) R → IsAttachedToParallelWeightForm (F := B) u ι R
def DisjointCMDescentImplication : Prop := GaloisRepParallelEvenWeight → CommonInductionMember → CuspidalityParallelWeight → InfinitesimalCharWeakBaseChange → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → TotallyRealFunctoriality.C3T → CyclicBaseChange.BcF → BaseChangeInductionTraces → CentralCharacterFromSatake → DisjointCMDescent
def SolubleDescentParallelWeight : Prop := ∀ (l u : ℕ) [Fact l.Prime] (F B : Fld) [NumberField F] [NumberField B] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)),
  Odd u → TR F → TR B → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R → Irr (Gal B) (red R) → IsAttachedToParallelWeightForm (F := B) u ι R →
  IsAttachedToParallelWeightForm (F := F) u ι R
def SolUOf : Prop := GaloisRepParallelEvenWeight → InfinitesimalCharWeakBaseChange → SolubleTowers.CyclicInductionAndBaseChange → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → SolubleDescentParallelWeight
def FontaineMazurOddWeightImplication : Prop := AutomorphyLifting.E.AutomorphyLiftingStepCM → LgK → DisjointCMDescent → SolubleDescentParallelWeight → ∀ C Q, 6 ≤ C → ResidualPotentialAutomorphy C Q → FontaineMazurOddWeight C Q
end TotallyRealModularity.G
