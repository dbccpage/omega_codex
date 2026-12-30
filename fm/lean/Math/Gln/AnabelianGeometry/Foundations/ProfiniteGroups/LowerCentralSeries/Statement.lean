import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NrLE

def ClosedLowerCentralTerm (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (j : ℕ) : Subgroup G :=
  (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j - 1)).topologicalClosure

def ZpowersClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i : ι) : Subgroup G :=
  (Subgroup.zpowers (x i)).topologicalClosure

def ConjugatorsAgreeModCentralTerm {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i0 : ι) (j : ℕ) (de : G ≃ₜ* G) (f : ι → G) : Prop :=
  (∀ i, de (x i) = f i * x i * (f i)⁻¹) ∧ ∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G j

def ExistsConjugatorAtDepth {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i0 : ι) (j : ℕ) (de : G ≃ₜ* G) : Prop :=
  ∃ f : ι → G, ConjugatorsAgreeModCentralTerm x i0 j de f

def Gen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  (Subgroup.closure (Set.range x)).topologicalClosure = ⊤

def Ce {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  ∀ i, Subgroup.centralizer {x i} ≤ ZpowersClosure x i

def AbelianizationIndependence {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  ∀ i m, i ≠ m → ∀ z ∈ ZpowersClosure x i, ∀ w ∈ ZpowersClosure x m, z * w ∈ ClosedLowerCentralTerm G 2 → z = 1

def Sep (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ y : G, (∀ j, y ∈ ClosedLowerCentralTerm G j) → y = 1

def PowerMapOnLowerCentralGraded : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x →
    (∀ (be : G ≃ₜ* G) (Q : ℕ) (g : ι → G), (∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹) →
      ∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm G j, be y * (y ^ (Q ^ j))⁻¹ ∈ ClosedLowerCentralTerm G (j + 1)) ∧
    (∀ j, 1 ≤ j → ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f → f i0 = 1 →
      ∀ y : G, de y * y⁻¹ ∈ ClosedLowerCentralTerm G (j + 1))

def ConjugatorClassMultiplicative : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x → Ce x → AbelianizationIndependence x → (∃ i, i ≠ i0) →
    (∀ j, 2 ≤ j → ∀ (de : G ≃ₜ* G) (f f' : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f → ConjugatorsAgreeModCentralTerm x i0 j de f' → f = f') ∧
    (∀ j, 1 ≤ j → ∀ (de : G ≃ₜ* G) (g : G), (∀ y, de y = g * y * g⁻¹) → ExistsConjugatorAtDepth x i0 j de) ∧
    (∀ j, 1 ≤ j → ∀ de de' : G ≃ₜ* G, ExistsConjugatorAtDepth x i0 j de → ExistsConjugatorAtDepth x i0 j de' → ExistsConjugatorAtDepth x i0 j (de'.trans de)) ∧
    (∀ j, 1 ≤ j → ∀ de : G ≃ₜ* G, ExistsConjugatorAtDepth x i0 j de → ExistsConjugatorAtDepth x i0 j de.symm) ∧
    (∀ j, 2 ≤ j → ∀ (de de' : G ≃ₜ* G) (f f' : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f → ConjugatorsAgreeModCentralTerm x i0 j de' f' →
      ConjugatorsAgreeModCentralTerm x i0 j (de'.trans de) (fun i => de (f' i) * f i) ∧
      ∀ i, ((f' i * (f' i0)⁻¹) * (f i * (f i0)⁻¹))⁻¹ *
        (de (f' i) * f i * (de (f' i0) * f i0)⁻¹) ∈ ClosedLowerCentralTerm G (j + 1)) ∧
    (∀ j, 2 ≤ j → ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f →
      (ExistsConjugatorAtDepth x i0 (j + 1) de ↔ ∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G (j + 1))) ∧
    (∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 1 de f →
      (ExistsConjugatorAtDepth x i0 2 de ↔ ∃ w : G, ∀ m, ∃ y ∈ ClosedLowerCentralTerm G 2, ∃ z ∈ ZpowersClosure x m, f m = w * y * z))

def ConjugatorClassUnderConjugation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x →
    ∀ (be : G ≃ₜ* G) (Q : ℕ) (g : ι → G), (∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹) →
    ∀ j, 1 ≤ j → ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f →
      ∃ f' : ι → G, ConjugatorsAgreeModCentralTerm x i0 j ((be.trans de).trans be.symm) f' ∧
        ∀ i, ((f' i * (f' i0)⁻¹) ^ (Q ^ j))⁻¹ * (f i * (f i0)⁻¹) ∈ ClosedLowerCentralTerm G (j + 1)

def FiltrationIntersectionInner : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x → Ce x → AbelianizationIndependence x → Sep G → (∃ i, i ≠ i0) →
    ∀ de : G ≃ₜ* G, (∀ j, 2 ≤ j → ExistsConjugatorAtDepth x i0 j de) → ∃ g : G, ∀ y, de y = g * y * g⁻¹

def CentralizerOpenNormalApproximation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    (ι : Type) [Finite ι] (x : ι → G) (i0 : ι), Ce x → AbelianizationIndependence x → (∃ i, i ≠ i0) →
    (∀ y : G, y ≠ 1 → ∃ V : OpenNormalSubgroup G, y ∉ (V : Subgroup G)) →
    ∀ V : OpenNormalSubgroup G, ∃ V' : OpenNormalSubgroup G, ∀ f : ι → G,
      (∀ i, f i * x i * (f i)⁻¹ * (x i)⁻¹ ∈ (V' : Subgroup G)) →
      (∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G 2) → ∀ i, f i ∈ (V : Subgroup G)

end NrLE
end G
end PadicSections
