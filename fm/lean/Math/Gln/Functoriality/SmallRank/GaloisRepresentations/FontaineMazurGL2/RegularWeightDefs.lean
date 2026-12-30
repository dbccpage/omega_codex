import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke RP)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual apM c1)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphicTensorProduct (Isob CF cf WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
noncomputable section
namespace TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]
def IsSymmetricWeightPairOfParity (w : ℤ) (s : Multiset ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ Even ((k : ℤ) - w) ∧ s = apM 2 k
def hw (q : ℕ) (w : ℤ) (s : Multiset ℂ) : ℂ[X] := (s.map fun α : ℂ => X - C ((q : ℂ) ^ ((w : ℂ) / 2) * α)).prod
def Sg {K : Fld} [NumberField K] (e : ℤ) (ω : Hecke K) : Prop := ∀ x : RP K → ℝˣ,
  ω.χ ((x, 1), 1) = ∏ v, (if 0 < (x v : ℝ) then 1 else -1 : ℂˣ) ^ e
def CentralCharacterAtInfinity : Prop := ∀ (w : ℤ) (K : Fld) [NumberField K] [IsTotallyReal K] (π : Cusp K (Fin 2)), π.Unitary →
  (∀ τ, IsSymmetricWeightPairOfParity w (π.inf τ)) → ∃ ω : Hecke K, π.IsCC ω ∧ Sg (w + 1) ω
def ExistsUnitaryTwistingCharacter : Prop := ∀ (e : ℤ) (F L : Fld) [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] (h : F ≤ L)
  (ω : Hecke F) (P : Ideal Zb) (hP : P.IsMaximal), Sg e ω → loc F P ≤ Gal L → ∃ χ : Hecke L, χ.cusp.Unitary ∧
    (∀ φ, ∃ m : ℤ, Even (m - e) ∧ χ.cusp.inf φ = {(m : ℂ) / 2}) ∧
    (∀ᶠ v in cofinite, χ.loc v (SymplecticTransfer.unif v) * χ.loc (AutomorphicTensorProduct.cv v) (SymplecticTransfer.unif (AutomorphicTensorProduct.cv v)) *
      ω.loc (AutomorphicTensorProduct.und h v) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h v)) ^ AutomorphicTensorProduct.fd h v = 1) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc (pt L P hP).v)
def TwoCharactersRegularWeight : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (A : Isob K),
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 → (∀ φ, IsSymmetricWeightPairOfParity w (isobaricInfinitesimalCharacter A φ)) → (∃ π : Cusp K (Fin 2), A = {cf π two_pos}) ∨
    ∃ r : Rep 2 (Ol l), IsRep (Gal K) r ∧ (∀ g ∈ Gal K, (r g).val 0 1 = 0 ∧ (r g).val 1 0 = 0) ∧ ∀ P hP, (l : Zb) ∉ P →
      AutomorphicTensorProduct.SphI A (pt K P hP).v → UnramifiedWithFrobeniusCharpoly ι K P r (hw (GaloisComparison.qq K P) w (sI A P hP))
def CuspidalityRegularWeight : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (A : Isob K)
  (R : Rep 2 (Ol l)), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 → (∀ φ, IsSymmetricWeightPairOfParity w (isobaricInfinitesimalCharacter A φ)) → IsRep (Gal K) R → Irr (Gal K) (red R) →
  AlmostAllDegreeOnePlaces K (fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hw (GaloisComparison.qq K P) w (sI A P hP))) → ∃ π : Cusp K (Fin 2), A = {cf π two_pos}
def GaloisRepRegularParitiousWeight : Prop := ∀ (w : ℤ) (F : Fld) [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), π.Unitary → (∀ τ, IsSymmetricWeightPairOfParity w (π.inf τ)) → ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧
    ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R (hp π w P hP)
def GalWOf : Prop := AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → CentralCharacterAtInfinity → ExistsUnitaryTwistingCharacter → InfinitesimalCharWeakBaseChange → BcU → TwoCharactersRegularWeight → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → HilbertGaloisRepresentation.PatchG → HilbertGaloisRepresentation.SplitCMFieldFamilyExists → GaloisRepRegularParitiousWeight
def IsRegularPureWeight (w : ℤ) (h : HodgeTateWeightFamily l) : Prop := ∀ j, ∃ a b : ℤ, a < b ∧ a + b = w ∧ h j = {a, b}
def IsAttachedUnitaryOfWeight {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (w : ℤ) (h : HodgeTateWeightFamily l) (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) : Prop :=
  π.Unitary ∧ (∀ φ : Qb →+* ℂ, π.inf (φ.comp (algebraMap K Qb)) =
    (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x) ∧ IsAttachedHalfExponent π ι w R
def DisjointCMDescentRegular : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (B L₁ L₂ : Fld) [NumberField B] [NumberField L₁] [IsCMField L₁]
  [NumberField L₂] [IsCMField L₂] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l) (R : Rep 2 (Ol l)) (π₁ : Cusp L₁ (Fin 2)) (π₂ : Cusp L₂ (Fin 2)),
  IsRegularPureWeight w h → TR B → GalOver B L₁ → GalOver B L₂ → LinearlyDisjointFromGalois B L₂ L₁ → IsRep (Gal B) R → AutomorphyLifting.UnrAe B R →
  Irr (Gal (L₁ ⊔ L₂)) (red R) → IsAttachedUnitaryOfWeight ι w h R π₁ → IsAttachedUnitaryOfWeight ι w h R π₂ → ∃ π : Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def DisjointCMDescentRegularImplication : Prop := GaloisRepRegularParitiousWeight → CommonInductionMember → CuspidalityRegularWeight → InfinitesimalCharWeakBaseChange → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → TotallyRealFunctoriality.C3T → CyclicBaseChange.BcF → BaseChangeInductionTraces → DisjointCMDescentRegular
def SolubleDescentRegularWeight : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F B : Fld) [NumberField F] [NumberField B] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)), IsRegularPureWeight w h → TR F → TR B → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R → Irr (Gal B) (red R) →
  (∃ π : Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) → ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def SolWOf : Prop := GaloisRepRegularParitiousWeight → InfinitesimalCharWeakBaseChange → SolubleTowers.CyclicInductionAndBaseChange → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → SolubleDescentRegularWeight
def ThX : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
  (δ : G → (Ol l)ˣ), TR F → F ≤ L → IsRep (Gal F) (c1 δ) → (∀ c, IsComplexConjugation₄ c → δ c = 1) →
  (∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, (((δ g : Ol l) : Ql l) * eps l g ^ (1 - w)) ^ n = 1) →
  ∃ (θ : G → (Ol l)ˣ) (η : Hecke L) (m : (Qb →+* Ql l) → ℤ), η.cusp.Unitary ∧ IsAttachedHalfExponent η.cusp ι (1 - w) (c1 θ) ∧
    (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∀ g ∈ Gal L, θ g * θ (s * g * s⁻¹) = δ g) ∧ AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) ∧
    (∀ φ : Qb →+* ℂ, η.cusp.inf (φ.comp (algebraMap L Qb)) = {((1 - w : ℤ) : ℂ) / 2 - m (ι.symm.toRingHom.comp φ)}) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P (c1 θ) ∧ PadicHodge.D.dR 1 l L P (c1 θ) fun j => {m j}
def ThXOfUnitaryTwistingCharacter : Prop := ExistsUnitaryTwistingCharacter → ThX
def ResidualPotAutomorphyCyclotomicDegree (C : ℕ) (Q : ResidualMatrixCondition) : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) k₀ Y,
  C < l → TR F → FiniteDimensional ℚ X → GalOver F X → LargeResidualData Q F ρb k₀ Y → (∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) →
  ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧ GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    HasLargeImage₂ (Gal L) ρb k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L ρb ∧ (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def PotAutomorphyCyclotomicImplication : Prop := EllipticTateModule.T.TwistedModularCurvePoint → ModularityTotallyRealSubfields → LgK → IntersectionSolubleTotallyReal → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → BcX → CuspCM → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField
structure PotCrystallineRegularWeightRep (w : ℤ) (h : HodgeTateWeightFamily l) (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  odd : ∀ c, IsComplexConjugation₄ c → (gen R c).val.det = -1
  det : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, ((gen R g).val.det * eps l g ^ w) ^ n = 1
  hw : IsRegularPureWeight w h
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R h
def FontaineMazurFiniteInertia (C : ℕ) (Q : ResidualMatrixCondition) : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)) k₀ Y, C < l → TR F → PotCrystallineRegularWeightRep w h F R → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F R → LargeResidualData Q F (red R) k₀ Y →
  ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def FontaineMazurAnyRamification (Q : ResidualMatrixCondition) : Prop := ∃ C : ℕ, ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)) k₀ Y, C < l → TR F → PotCrystallineRegularWeightRep w h F R → LargeResidualData Q F (red R) k₀ Y →
  (∃ g ∈ Gal F, ek l g * (red R g).val.det = 1 ∧ ∀ m : ℕ, 0 < m → m ≤ 4 → ek l g ^ m ≠ 1) →
  ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def FontaineMazurFiniteInertiaImplication : Prop := AutomorphyLifting.X.LiftWF → AutomorphyLifting.E.At → LgK → ThX → DisjointCMDescentRegular → SolubleDescentRegularWeight → ∀ C Q, 6 ≤ C → ResidualPotentialAutomorphy C Q → FontaineMazurFiniteInertia C Q
def FontaineMazurAnyRamificationImplication : Prop := AutomorphyLifting.X.LiftMF → AutomorphyLifting.E.At → LgK → ThX → DisjointCMDescentRegular → SolubleDescentRegularWeight → ∀ C Q, 6 ≤ C → ResidualPotAutomorphyCyclotomicDegree C Q → FontaineMazurAnyRamification Q
end TotallyRealModularity.G
