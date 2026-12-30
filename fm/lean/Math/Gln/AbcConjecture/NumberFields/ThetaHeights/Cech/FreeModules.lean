module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Cech.Statements

@[expose] public section

noncomputable section

universe u

namespace AbcNumberFields.ThetaHeights.Cech

open GradedFreeComplex

def CechDiffCochain : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → MvLaurent ι B),
    (IsCechCochain n c → IsCechCochain (n + 1) (cechDiff c)) ∧
    (IsHomogeneousCochain μ c → IsHomogeneousCochain μ (cechDiff c))

def ConeHomotopyIdentity : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → MvLaurent ι B),
    cechDiff (coneHomotopy vertex c) + coneHomotopy vertex (cechDiff c) = c

def ConeHomotopyCochain : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → MvLaurent ι B),
    IsCechCochain n c → IsHomogeneousCochain μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    IsCechCochain (n - 1) (coneHomotopy (nonnegVertex i₀) c) ∧
      IsHomogeneousCochain μ (coneHomotopy (nonnegVertex i₀) c)

def FreeCechExact : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → MvLaurent ι B),
    IsCechCochain n c → IsHomogeneousCochain μ c → cechDiff c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, IsCechCochain (n - 1) b ∧ IsHomogeneousCochain μ b ∧ cechDiff b = c

def FreeCechExactOf : Prop :=
  ConeHomotopyIdentity.{u} → ConeHomotopyCochain.{u} → FreeCechExact.{u}

def ZigzagStepFrom : Prop :=
  CechDiffCechDiff.{u} → CechDiffCochain.{u} → ActIsCechCochain.{u} → ActCechDiff.{u} →
    HomogeneousLiftCochain.{u} → LocalExactCochain.{u} → FreeCechExact.{u} → ZigzagStep.{u}

end AbcNumberFields.ThetaHeights.Cech
