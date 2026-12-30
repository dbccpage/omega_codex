import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.GaussRingDivisors
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.OrderTwoCharacter
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.UnramifiedCharacters
noncomputable section
open Classical UpperHalfPlane Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.B PadicSections.Fuchs
open ArtinSchreierPicard (Val)
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def HasBoundedPoleAtOrbit (N : ℕ+) (n : ℕ) (y : G) (z : ℍ) (a : M) : Prop := a ∈ X.K (S.ComponentFuchsianGroup N y) ∧ ∀ w k, X.HasMeromorphicOrderAt a w k → -(n : ℤ) ≤ k ∧ (k < 0 → S.LevelEquivalent N z y w y)
def BoundedPoleValueVectors (N : ℕ+) (n : ℕ) (y : G) {m : ℕ} (z : Fin (m + 1) → ℍ) : Set (Fin m → ℂ) := {v | ∃ a, S.HasBoundedPoleAtOrbit X N n y (z 0) a ∧ ∀ i, X.HasMeromorphicValueAt a (z i.succ) (v i)}
def IsPointConfigurationOnComponent (N : ℕ+) {m : ℕ} (h : Fin (m + 1) → ℍ) (x : Fin (m + 1) → G) (y : G) (z : Fin (m + 1) → ℍ) : Prop :=
  (∀ i, S.LevelEquivalent N (z i) y (h i) (x i)) ∧ ∀ i : Fin m, ¬ S.LevelEquivalent N (z 0) y (z i.succ) y
def IsLevelFieldIdentification (N : ℕ+) (r y : G) {Γ : Subgroup SL(2, ℝ)} (i : X.K (S.ComponentFuchsianGroup N r) →ₐ[ℂ] X.K Γ) : Prop := ∃ d ∈ S.De, y⁻¹ * d.1 * r ∈ S.U N ∧ ∀ a, (i a).1 = X.act d.2 a.1
def Bd (ν : ℕ+ → ℕ) : Prop := ∀ N y g, IsGenus ℂ (X.K (S.ComponentFuchsianGroup N y)) g → 2 * g ≤ ν N
def G0 (ν : ℕ+ → ℕ) (h : ℍ) (σ : AbsoluteGaloisGroupRationals) (r : G) : Prop := σ ∈ S.W h ∧ r ∈ S.StabilizerCentralizer h ∧ ∀ N (m : ℕ) (x : Fin (m + 1) → G) y z, S.IsPointConfigurationOnComponent N (fun _ => h) x y z →
  ∃ y' z', S.IsPointConfigurationOnComponent N (fun _ => h) (fun i => r * x i) y' z' ∧ ∀ n, ν N ≤ n → ∀ v : Fin m → Qb, (fun i => (v i : ℂ)) ∈ S.BoundedPoleValueVectors X N n y z → (fun i => (σ (v i) : ℂ)) ∈ S.BoundedPoleValueVectors X N n y' z'
end ShimuraDatum
def IsPlaceOfUpperHalfPlanePoint {M : Type} [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) {Γ : Subgroup SL(2, ℝ)} (z : ℍ) (P : HPlace ℂ (X.K Γ)) : Prop := ∀ a c, Val P a c ↔ X.HasMeromorphicValueAt a.1 z c
def T1 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, Fr Γ → IsFunField ℂ (X.K Γ) ∧ Infinite Γ ∧ ∃ P : ℍ → HPlace ℂ (X.K Γ), Function.Surjective P ∧ ∀ z, (∀ Q, IsPlaceOfUpperHalfPlanePoint X z Q ↔ Q = P z) ∧
  (∀ z', P z = P z' ↔ ∃ γ ∈ Γ, γ • z = z') ∧ ∀ a, (IsUnif (P z) a ↔ X.HasMeromorphicOrderAt a.1 z 1) ∧ ∀ n : ℕ,
    (a ∈ LSp (Finsupp.single (P z) (n : ℤ)) ↔ ∀ w k, X.HasMeromorphicOrderAt a.1 w k → -(n : ℤ) ≤ k ∧ (k < 0 → ∃ γ ∈ Γ, γ • z = w))
def T2 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ Γ' (h : X.K Γ ≤ X.K Γ'), Fr Γ → Fr Γ' → Γ' ≤ Γ ∧ Γ'.relIndex Γ ≠ 0 ∧ dg (IntermediateField.inclusion h) = Γ'.relIndex Γ ∧ IsUnramifiedEmbedding (IntermediateField.inclusion h) ∧
  ((∀ γ ∈ Γ, ∀ δ ∈ Γ', γ * δ * γ⁻¹ ∈ Γ') → (∀ l : ℕ, (∀ γ ∈ Γ, ∃ k : ℕ, γ ^ l ^ k ∈ Γ') → IsUnramifiedGaloisLExtension₃ (IntermediateField.inclusion h) l) ∧
    ∃ P : Subgroup (X.K Γ' ≃ₐ[ℂ] X.K Γ'), Nat.card P = Γ'.relIndex Γ ∧ ∀ s ∈ P, ∃ γ ∈ Γ, ∀ a, (s a).1 = X.act γ a.1)
def ValueVectorBoundStatement : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → (∃ ν, S.Bd X ν) ∧ (∃ R, S.Tr X R) ∧ ∀ N n y (m : ℕ) (z : Fin (m + 1) → ℍ), (∃ W : Submodule ℂ (Fin m → ℂ), S.BoundedPoleValueVectors X N n y z = W) ∧
  ∀ y' z', (∀ i, S.LevelEquivalent N (z i) y (z' i) y') → S.BoundedPoleValueVectors X N n y z = S.BoundedPoleValueVectors X N n y' z'
def CorrespondenceReductionStatement : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ N p O H r r₁ y x (A : Gd p O (X.K (S.ComponentFuchsianGroup N r))) (A₁ : Gd p O (X.K (S.ComponentFuchsianGroup N r₁)))
  (i : _ →ₐ[ℂ] X.K (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N (y * x))) (i₁ : _ →ₐ[ℂ] X.K (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N (y * x))), p ≠ 3 → S.IsHeckeNeighbourSet N p Set.univ H → x ∈ H → DegreeLtPrime A → DegreeLtPrime A₁ →
  S.IsLevelFieldIdentification X N r y i → S.IsLevelFieldIdentification X N r₁ (y * x) i₁ → IsCompatibleUnramifiedCoverPair A A₁ i i₁ ∧ (dg i₁ = p + 1 → ∀ x' ∈ H, ∀ x'' ∈ H, ∃ d ∈ S.De, (y * x)⁻¹ * d.1 * (y * x) ∈ S.U N ∧ (y * x * x')⁻¹ * d.1 * (y * x * x'') ∈ S.U N)
def CotangentLineNorm : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ N p O c (A : ∀ r ∈ Set.range c, Gd p O (X.K (S.ComponentFuchsianGroup N r))), S.IsDoubleCosetRepresentatives N c → ∃ nm : ℍ → G → ℂˣ,
  (∀ z y, ∀ d ∈ S.De, ∀ k ∈ S.U N, O.valuation (nm (d.2 • z) (d.1 * y * k) : ℂ) = O.valuation (jj d.2 z * nm z y)) ∧
  ∀ y y₁, ∃ (i : _ →ₐ[ℂ] X.K (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N y₁)) (i₁ : _ →ₐ[ℂ] X.K (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N y₁)), S.IsLevelFieldIdentification X N (c y) y i ∧ S.IsLevelFieldIdentification X N (c y₁) y₁ i₁ ∧
    ∀ z P, IsPlaceOfUpperHalfPlanePoint X z P → IsDiscParameterRatio (A _ ⟨y, rfl⟩) (A _ ⟨y₁, rfl⟩) i i₁ P (nm z y₁ / nm z y)
def FrobeniusReductionStatement : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ N p O (u : ValuationSubring Qb) H c (A : ∀ r ∈ Set.range c, Gd p O (X.K (S.ComponentFuchsianGroup N r))) h y, S.IsDoubleCosetRepresentatives N c → (∀ r hr, DegreeLtPrime (A r hr)) → p ≠ 3 →
  (∀ a : Qb, (a : ℂ) ∈ O ↔ a ∈ u) → S.IsHeckeNeighbourSet N p Set.univ H → S.IsCMPointWithNeighbourElement N p u H h y → ∃ ρ, IsFrobeniusSemilinear (A _ ⟨y, rfl⟩) (A _ ⟨S.pi h u * y, rfl⟩) ρ ∧
    ∀ h' y' z, S.IsCMPointWithNeighbourElement N p u H h' y' → S.LevelEquivalent N z (c y) h' y' → ∃ z₁, S.LevelEquivalent N z₁ (c (S.pi h u * y)) h' (S.pi h' u * y') ∧ ∀ P P₁, IsPlaceOfUpperHalfPlanePoint X z P → IsPlaceOfUpperHalfPlanePoint X z₁ P₁ → MatchesReducedPlaces _ _ ρ P P₁
def GenusBoundFirstConsequence : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν, S.Bd X ν → ∀ N n (m : ℕ) (h : Fin (m + 1) → ℍ) (x : Fin (m + 1) → G), ν N ≤ n → (∀ i, S.IsCMPoint (h i)) →
  ∃ (T : Finset ℂ) (e : ℕ), e ≠ 0 ∧ ∀ p u σ O, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ e → (∀ i, σ ∈ S.W (h i)) → IsPadicPlaceOfComplex p O → (∀ a : Qb, (a : ℂ) ∈ O ↔ a ∈ u) → (∀ a ∈ T, a ∈ O) →
    (∀ i, S.pi (h i) u ∈ S.StabilizerCentralizer (h i)) ∧ ∀ t y z, (∀ i, t i ∈ S.StabilizerCentralizer (h i)) → S.IsPointConfigurationOnComponent N h (t * x) y z → ∃ y' z', S.IsPointConfigurationOnComponent N h (fun i => S.pi (h i) u * t i * x i) y' z' ∧
      ∀ v ∈ S.BoundedPoleValueVectors X N n y z, (∀ i, v i ∈ O) → ∃ v' ∈ S.BoundedPoleValueVectors X N n y' z', ∀ i, v' i ∈ O ∧ O.valuation (v' i - v i ^ p) < 1
def GenusBoundSecondConsequence : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν, S.Bd X ν → ∀ N n y (m : ℕ) (z : Fin (m + 1) → ℍ), ν N ≤ n → (∀ i, S.IsCMPoint (z i)) → S.IsPointConfigurationOnComponent N z (fun _ => y) y z →
  S.BoundedPoleValueVectors X N n y z ⊆ Submodule.span ℂ {v | v ∈ S.BoundedPoleValueVectors X N n y z ∧ ∀ i, IsAlgebraic ℚ (v i)}
def G1 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h, S.Bd X ν → S.IsCMPoint h → ∃ Q : Subgroup (AbsoluteGaloisGroupRationals × G), (∀ q, q ∈ Q ↔ S.G0 X ν h q.1 q.2) ∧ IsClosed (Q : Set (AbsoluteGaloisGroupRationals × G)) ∧ ∀ s ∈ S.PointStabilizerSet h, (1, s) ∈ Q
def G2 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r, S.Bd X ν → S.IsCMPoint h → (∀ n : ℕ, n ≠ 0 →
  (σ, r) ∈ closure {q : AbsoluteGaloisGroupRationals × G | q.1 ∈ S.W h ∧ ∃ p u, IsFrobeniusAtValuation₂ p u q.1 ∧ ¬ p ∣ n ∧ ∃ s ∈ S.PointStabilizerSet h, q.2 = s * S.pi h u}) → S.G0 X ν h σ r
def F1 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r (s : ℂ ≃+* ℂ) N y, S.Bd X ν → S.IsCMPoint h → S.G0 X ν h σ r → (∀ c : Qb, s c = σ c) → ∃ f : X.K (S.ComponentFuchsianGroup N y) →+* X.K (S.ComponentFuchsianGroup N (r * y)),
  ∀ a x z z', S.LevelEquivalent N z y h x → S.LevelEquivalent N z' (r * y) h (r * x) → (∀ c, X.HasMeromorphicValueAt a.1 z c → X.HasMeromorphicValueAt (f a).1 z' (s c)) ∧ ∀ n, ν N ≤ n → S.HasBoundedPoleAtOrbit X N n y z a.1 → S.HasBoundedPoleAtOrbit X N n (r * y) z' (f a).1
def F2 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r (s : ℂ ≃+* ℂ) R, S.Tr X R → S.Bd X ν → S.IsCMPoint h → S.G0 X ν h σ r → (∀ c : Qb, s c = σ c) → ∃ f, IsSemilinearEquivariantAut R s f ∧
  ∀ φ y, (∀ c, X.HasMeromorphicValueAt (φ.1 y) h c → X.HasMeromorphicValueAt ((f φ).1 (r * y)) h (s c)) ∧ (φ.1 y = 0 → (f φ).1 (r * y) = 0) ∧
    ∀ N n, S.IsEquivariantOfLevel X N φ.1 → ν N ≤ n → S.HasBoundedPoleAtOrbit X N n y h (φ.1 y) → S.HasBoundedPoleAtOrbit X N n (r * y) h ((f φ).1 (r * y))
def G3 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h, S.Bd X ν → S.IsCMPoint h → ∃ r, IsReciprocityMap S h r ∧ ∀ σ ∈ S.W h, S.G0 X ν h σ (r σ)
def OpenStabilizerQuotient : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ R, S.Tr X R → ∀ B : Submodule ℂ R, (∀ (φ : R) (J : Finset Qb), (∀ s f, IsSemilinearEquivariantAut R s f → (∀ c ∈ J, s (c : ℂ) = c) → f φ = φ) → φ ∈ B) →
  ∀ ψ : R, ∃ α ∈ B, ∃ β ∈ B, (∀ y, β.1 y ≠ 0) ∧ ψ * β = α
def DegreeOneFrobeniusDenseOfHermite : Prop := HermiteFrobeniusOpenSubgroup → DegreeOneFrobeniusDense
def TowerFirstImplication : Prop := Fuchs.OrdersValuesRootsChainRule → B1 → M0 → T1
def TowerSecondImplication : Prop := FiniteOrderCharactersAndFieldGroup → M0 → T1 → T2
def ValueVectorBoundImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → T0 → T1 → ValueVectorBoundStatement
def CorrespondenceReductionImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → P0 → T0 → T1 → T2 → L7 → CorrespondenceReductionStatement
def OpenStabilizerFirstImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → T0 → T1 → R1 → R2 → CotangentLineNorm
def FrobeniusReductionImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → P0 → T0 → T1 → CorrespondenceReductionStatement → CotangentLineNorm → E1 → E2 → FrobeniusReductionStatement
def OpenStabilizerSecondImplication : Prop := M0 → T0 → T1 → ValueVectorBoundStatement → LA → AA → LF → FrobeniusReductionStatement → GenusBoundFirstConsequence
def OpenStabilizerThirdImplication : Prop := T0 → ValueVectorBoundStatement → LA → DegreeOneFrobeniusDense → AlmostAllPrimesValuationProperty → GenusBoundFirstConsequence → GenusBoundSecondConsequence
def CanonicalModelFirstImplication₂ : Prop := T0 → ValueVectorBoundStatement → LA → GenusBoundSecondConsequence → G1
def CanonicalModelSecondImplication₂ : Prop := T0 → ValueVectorBoundStatement → LA → AlmostAllPrimesValuationProperty → GenusBoundFirstConsequence → G2
def OpenStabilizerFourthImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → T0 → T1 → ValueVectorBoundStatement → GenusBoundSecondConsequence → G1 → F1
def CanonicalModelAuxiliaryImplication : Prop := Fuchs.OrdersValuesRootsChainRule → FiniteOrderCharactersAndFieldGroup → M0 → T0 → T1 → TowerFunctionSeparation
def OpenStabilizerFifthImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0 → T0 → T1 → G1 → TowerFunctionSeparation → F1 → F2
def CanonicalModelFourthImplication₂ : Prop := FunctionFieldIsomorphismLifting → M0 → T0 → T1 → TowerFunctionSeparation → R3
def CanonicalModelThirdImplication₂ : Prop := M0 → T0 → ValueVectorBoundStatement → DegreeOneFrobeniusDense → G1 → G2 → TowerFunctionSeparation → F2 → ShimuraFunctionRingProperty → G3
def OpenStabilizerSixthImplication : Prop := ComplexAutExtendRestrict → Fuchs.OrdersValuesRootsChainRule → M0 → T0 → T1 → ValueVectorBoundStatement → LA → TowerFunctionSeparation → F2 → ShimuraFunctionRingProperty → G3 → OpenStabilizerQuotient
def OpenStabilizerSeventhImplication : Prop := M0 → ValueVectorBoundStatement → ComplexAutExtendRestrict → F2 → ShimuraFunctionRingProperty → G3 → OpenStabilizerQuotient → TowerAutomorphismStatement
def AlgebraicClosureTransfer₂ : Prop := ∀ l, AuxiliaryPrimeCharacterProperty (HE.Cl ℚ) l → AuxiliaryPrimeCharacterProperty Qb l
def OpenStabilizerOddPrimeImplication : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → HermiteFrobeniusOpenSubgroup → CharactersAndValuations.FixedFieldPrimesAndOrbits → PrimeExponentGaloisCohomology.ProfiniteCohomologyLemma l → PrimeExponentGaloisCohomology.FirstCyclotomicTrivialStatement l → PrimeExponentGaloisCohomology.KummerCocycleDescription l → PrimeExponentGaloisCohomology.DecompositionFixedElements l → PrimeExponentGaloisCohomology.LocalIntegerPlaceStatement l → PrimeExponentGaloisCohomology.GlobalCocycleFiniteSupport l → AuxiliaryPrimeCharacterProperty (HE.Cl ℚ) l
def OpenStabilizerPrimeTwoImplication : Prop := HermiteFrobeniusOpenSubgroup → CharactersAndValuations.FixedFieldPrimesAndOrbits → ModTwoCohomologyClasses.HasseGlobalDualityApproximation → ModTwoCohomologyClasses.LocalDualityAtEveryPlace → ModTwoCohomologyClasses.LocalCharacterDimension → ModTwoCohomologyClasses.CharactersUnramifiedOffOrbits → ModTwoCohomologyClasses.UnramifiedCharactersLine → ModTwoCohomologyClasses.KummerTheoryClosedSubgroup → ModTwoCohomologyClasses.DensityAndHenselSquares → ModTwoCohomologyClasses.SqrtUnramifiedIffEvenOrder → ModTwoCohomologyClasses.DecompositionGroupProperties → ModTwoCohomologyClasses.GlobalCharacterCount → AuxiliaryPrimeCharacterProperty (HE.Cl ℚ) 2
end PadicSections.G.ShimuraCanonicalModel
