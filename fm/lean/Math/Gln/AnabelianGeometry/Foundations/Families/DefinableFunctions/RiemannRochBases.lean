import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def AAs (PL : Set (ValuationSubring (HE.Cl K))) (P : {s // s ∈ PL} → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ s : {s // s ∈ PL}, HE.below s.1 ∉ S → P s

def cuspDiv (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) : HDiv (kF (K := K) p) (C.L s) :=
  ∑ c, Finsupp.single (C.S s c) 1

variable (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)

def atM {m : ℕ} (f : (o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m 1)) → (TypeFamilyOnPlaces C PL ze m 1).L o.i) (s : {s // s ∈ PL}) : C.L s.1 :=
  f (placeAsSizeZeroObject m 1 s)

def O2G (m : ℕ) : Prop :=
  ∀ ta ∈ definableFunctionRing (TypeFamilyOnPlaces C PL ze m 1) 0,
    AAs PL (fun s => ta (placeAsSizeZeroObject m 1 s) = 0) ∨ AAs PL (fun s => ta (placeAsSizeZeroObject m 1 s) ≠ 0)

def SpanOut (h0 : 0 < n) (m e₀ : ℕ) : Prop :=
  ∃ (N : ℕ) (z : Fin N → (o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m 1)) → (TypeFamilyOnPlaces C PL ze m 1).L o.i),
    (∀ j, z j ∈ dfFn (TypeFamilyOnPlaces C PL ze m 1) 0) ∧
    ∃ s : ℕ → {s // s ∈ PL}, Function.Injective (fun i => HE.below (s i).1) ∧
      ∃ e₁ : ℕ, ∀ᶠ i in Filter.atTop,
        (∀ j, atM C PL ze (z j) (s i) ∈ LSp (K := kF (K := K) p) (F := C.L (s i).1) ((e₁ : ℤ) • cuspDiv C (s i).1)) ∧
        LSp (K := kF (K := K) p) (F := C.L (s i).1) ((e₀ : ℤ) • Finsupp.single (C.S (s i).1 ⟨0, h0⟩) 1) ≤
          Submodule.span (kF (K := K) p) (Set.range fun j => atM C PL ze (z j) (s i))

def BasOut (h0 : 0 < n) (m e₀ : ℕ) : Prop :=
  ∃ (Y : Fin (e₀ + 1 - C.g) → (o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m 1)) → (TypeFamilyOnPlaces C PL ze m 1).L o.i)
    (od : Fin (e₀ + 1 - C.g) → ℕ), StrictMono od ∧ (∀ j, Y j ∈ dfFn (TypeFamilyOnPlaces C PL ze m 1) 0) ∧
    AAs PL fun s =>
      (∀ j, atM C PL ze (Y j) s ∈ LSp (K := kF (K := K) p) (F := C.L s.1)
          ((od j : ℤ) • Finsupp.single (C.S s.1 ⟨0, h0⟩) 1) ∧
        atM C PL ze (Y j) s ∉ LSp (K := kF (K := K) p) (F := C.L s.1)
          (((od j : ℤ) - 1) • Finsupp.single (C.S s.1 ⟨0, h0⟩) 1)) ∧
      Submodule.span (kF (K := K) p) (Set.range fun j => atM C PL ze (Y j) s) =
        LSp (K := kF (K := K) p) (F := C.L s.1) ((e₀ : ℤ) • Finsupp.single (C.S s.1 ⟨0, h0⟩) 1)

def DefinableRiemannRochBasis : Prop := ∀ (p l n : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (h0 : 0 < n) (m : ℕ),
  1 ≤ C.g → GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m 1) → O2G C PL ze m → SpanOut C PL ze h0 m (4 * C.g + 2) →
    BasOut C PL ze h0 m (4 * C.g + 2)

end HR
end G
end PadicSections
