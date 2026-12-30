import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def TameLocalGroupStructure : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (m : ℕ), FiniteDimensional K F → ¬ p ∣ m →
  IsUniformiserOfSubfield F.toSubfield w (t ^ m) → (∀ (U : Subgroup (HE.GK K)) (i : HE.GK K), IsOpen (U : Set (HE.GK K)) → i ∈ F.fixingSubgroup → HE.InertAt i w → i t = t →
    i ∈ Subgroup.closure {x | x ∈ F.fixingSubgroup ∧ HE.InertAt x w ∧ (x ∈ U ∨ ∃ z ∈ F.fixingSubgroup, HE.InertAt z w ∧ x = z ^ m)}) ∧
  ∀ a g, g ∈ F.fixingSubgroup → HE.Fr p g w a → (∀ c : HE.Cl K, c ^ p ^ a = c → c ∈ F) → ∃ g₀ ∈ F.fixingSubgroup, g₀ t = t ∧ HE.Fr p g₀ w a ∧
    ∀ c : HE.Cl K, g₀ c = c → (∀ i ∈ F.fixingSubgroup, i t = t → HE.InertAt i w → i c = c) → ∀ h ∈ F.fixingSubgroup, h t = t → HE.act h w = w → h c = c
def ConstantFixesQuotient : Prop := ForallWittFrameAtPlace fun p _ K _ _ E a F y _ ι w => IsUniformiserOfSubfield F.toSubfield w y → (∃ g ∈ F.fixingSubgroup, HE.Fr p g w a) → ∀ (x : (RamifiedWittVector p E (HE.Cl K))ˣ) c₁ c₂ (m : ℕ) (t : HE.Cl K),
  IsUnit c₁ → fr p E _ a (x : RamifiedWittVector p E (HE.Cl K)) * ι c₁ = (x : RamifiedWittVector p E (HE.Cl K)) * ι c₂ → ¬ p ∣ m → t ^ m = y → (∀ g ∈ F.fixingSubgroup, HE.InertAt g w → WittDigitGaloisAction p E g (x : RamifiedWittVector p E (HE.Cl K)) ^ m = (x : RamifiedWittVector p E (HE.Cl K)) ^ m) →
  ∃ γ κ : (RamifiedWittVector p E (kF (K := K) p))ˣ, fr p E _ a (γ : RamifiedWittVector p E (kF (K := K) p)) = (κ : RamifiedWittVector p E (kF (K := K) p)) * γ ∧ fr p E _ a (κ : RamifiedWittVector p E (kF (K := K) p)) = κ ∧ ∀ h ∈ F.fixingSubgroup, h t = t → HE.act h w = w →
    WittDigitGaloisAction p E h ((x : RamifiedWittVector p E (HE.Cl K)) * wm p E (kF (K := K) p).subtype (γ : RamifiedWittVector p E (kF (K := K) p))) = (x : RamifiedWittVector p E (HE.Cl K)) * wm p E (kF (K := K) p).subtype (γ : RamifiedWittVector p E (kF (K := K) p))
def ForallCorrespondenceKummerElement (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : Cv K) (_ : ℕ) (_ : HE.Cl K), Prop) : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ =>
  ∀ (X₀ Y₀ X Y : Cv K) C₀ C a b y x₁ x₂ ρ V a' α, FiniteDimensional K X₀.F → Cor p l X₀ Y₀ C₀ → C ≤ C₀ → IsConstantFieldExtension₃ p X₀ a X → IsConstantFieldExtension₃ p Y₀ a Y → y ∈ Y₀.F →
    IsHighSystemFamily p l θ X Y C a b ![y] ![x₁] ![x₂] ρ V → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 0)) α → P p l K X₀ b α
def KummerElementPowerInvariance : Prop := ForallCorrespondenceKummerElement fun p l _ _ _ _ _ X₀ b α => ∀ g ∈ GeometricProLKernelSet p l X₀, (∀ f, l ^ b ∣ p ^ f - 1 → g (α ^ (2 * (p ^ f - 1))) = α ^ (2 * (p ^ f - 1))) ∧
  ∀ γ ∈ X₀.G, g ((γ α / α) ^ 2) = (γ α / α) ^ 2
def KX : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => (∀ b x₁ x₂, IsHighExponentPair p l (l ^ b) x₁ x₂ → IsHighExponentPair p l (l ^ b) (p * x₁ % l ^ b) (p * x₂ % l ^ b)) ∧
  ∀ (X Y : Cv K) C a b s y x₁ x₂ ρ V, IsHighSystemFamily (s := s) p l θ X Y C a b y x₁ x₂ ρ V → ∃ a', ∀ i, ∃ α, IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V i)) α
def SingleEulerFactor : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (q : O) (s : ℕ) (t d : Fin s → O) (i₀ : Fin s), q ≠ 0 → ¬ IsUnit (t i₀) →
  ¬ IsUnit (d i₀) → ∃ k₀ : ℕ, ∀ (k : Fin s → ℕ) (c : O) (T : ℕ → Fin s → O) (e : ℕ) Λ, k₀ ≤ k i₀ → 1 ≤ e → (∀ i, T 0 i = 2 ∧ T 1 i = t i ∧ ∀ m, T (m + 2) i = t i * T (m + 1) i - d i * T m i) →
    HasLogDerivativePowerSums Λ (fun n => if e ∣ n then (e : O) * c ^ (n / e) * ∏ i, hs (T (n / e) i) (d i ^ (n / e)) (k i) else 0) → ∀ n, 1 ≤ n → q ^ (n / e) ∣ PowerSeries.coeff n Λ ∧
      (¬ e ∣ n → PowerSeries.coeff n Λ = 0)
def ConstantFixesQuotientReduction : Prop := W2 → W3 → W4 → TameLocalGroupStructure → ConstantFixesQuotient
def LocalCharacterOfTameInertia : Prop := CompletionAfterTameRoot → NonOrdinaryLocalStep → ConstantFixesQuotient → LocalMatrixPairComparison
def KummerUnitRootCharacterConsequence : Prop := HighFamilyPullbackProperties → RepresentationFamilyFiniteSet → KummerElementUnitRootCharacter → KX
def KummerPowerInvarianceReduction : Prop := R1 → CorrespondenceConstructions → FrobeniusElementsExist₃ → KummerElementPairStatement → KX → FrobeniusTwistKummerComparison → KummerElementPowerInvariance
def UniformInvarianceOfPowerInvariance : Prop := HighFamilyPullbackProperties → RepresentationFamilyFiniteSet → KX → KummerElementPowerInvariance → LocalCharacterFiniteSetBound → OrderCongruenceOnOrbits → UniformFiniteSetInvariance
def EulerProductReduction₄ : Prop := W4 → EulerProductLogDerivative → LogDerivativeLaws → SingleEulerFactor → OrdinaryEulerProductStatement
def InfinitelyManyPrimesDividingPowers : Prop := (∀ l q B : ℕ, l.Prime → 2 ≤ q → ∃ r i : ℕ, r.Prime ∧ B < r ∧ r ∣ q ^ l ^ i - 1) ∧ ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (u : HE.Cl K),
  FiniteDimensional K F → (∀ B, ∃ r : ℕ, B < r ∧ ∃ z ∈ F, u = z ^ r) → u ∈ HE.kSet (K := K) p
def Sph : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (g : HE.GK K) (M : ℕ) (h : ZMod M → (HE.Cl K)ˣ), FiniteDimensional K F → 1 ≤ M →
  (∀ z, z ∈ F ↔ g z ∈ F) → (∀ t, (h t : HE.Cl K) ∈ F) → (∀ t t', g ((h t : HE.Cl K) / h t') / ((h (t + 1) : HE.Cl K) / h (t' + 1)) ∈ HE.kSet (K := K) p) →
  (∀ t t', (h t : HE.Cl K) / h t' ∈ HE.kSet (K := K) p → t = t') → ∀ (t₀ t₁ t₂ : ZMod M) (a b : ℤ), t₀ ≠ t₁ → t₀ ≠ t₂ → t₁ ≠ t₂ →
    ((h t₁ : HE.Cl K) / h t₀) ^ a * ((h t₂ : HE.Cl K) / h t₀) ^ b ∈ HE.kSet (K := K) p → a = 0 ∧ b = 0

end AffineCurveCorrespondences
end G
end PadicSections

end
