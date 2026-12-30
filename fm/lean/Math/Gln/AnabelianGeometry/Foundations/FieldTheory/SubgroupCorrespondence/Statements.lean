import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04

namespace PadicSections
namespace G

def PartnerInfDelta : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    partner al (Delta ka₂ K₂ l) = Delta ka₁ K₁ l ∧
    ∀ H : Subgroup (Gal ka₂ K₂ l), partner al (H ⊓ Delta ka₂ K₂ l) = partner al H ⊓ Delta ka₁ K₁ l

def PartnerOpenSubgroupsCorrespond : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ H : Subgroup (Gal ka₂ K₂ l), (IsOpenSub H ↔ IsOpenSub (partner al H)) ∧
      (IsOpenInfGeometric H ↔ IsOpenInfGeometric (partner al H))

def PartnerConjugation₂ : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (g : Gal ka₂ K₂ l) (H : Subgroup (Gal ka₂ K₂ l)),
      partner al (conjSub g H) = conjSub (al g) (partner al H)

def LevelFixedFieldGaloisCorrespondence : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ S : Subgroup (Gal ka K l), (IsOpenSub S ∨ IsOpenInfGeometric S) →
      (Fix S).fixingSubgroup = S ∧
      ∀ T : Subgroup (Gal ka K l), (IsOpenSub T ∨ IsOpenInfGeometric T) → (Fix S ≤ Fix T ↔ T ≤ S)

def OpenSubgroupFixedFieldDegree : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      FiniteDimensional K (Fix H) ∧ Module.finrank K (Fix H) = H.index

end G
end PadicSections
