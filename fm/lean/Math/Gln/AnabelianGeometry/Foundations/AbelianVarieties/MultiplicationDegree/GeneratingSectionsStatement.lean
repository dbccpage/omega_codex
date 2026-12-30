import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Defs

noncomputable section

open Classical

namespace PadicSections.G.SectionGeneratorsGradedCount

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree

def BasePointFreeSectionGenerators : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ Z : T.M, ∃ (M r : ℕ) (g : Fin (r + 1) → T.M → Ω), 2 ≤ M ∧
    (∀ i, g i ∈ T.Sec (k0 K k Ω) M 0) ∧ g 0 Z ≠ 0 ∧ (∀ Y, ∃ i, g i Y ≠ 0) ∧
    SectionRatioField K k Ω T Z = k0 K k Ω ⊔ IntermediateField.adjoin K (Set.range fun i => g i Z / g 0 Z)

def SectionRatioIntegral : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (X : T.M) (M r : ℕ) (g : Fin (r + 1) → T.M → Ω) (τ : Ω), 2 ≤ M →
    (∀ i, g i ∈ T.Sec (k0 K k Ω) M 0) → g 0 (p • X) ≠ 0 → (∀ Y, ∃ i, g i Y ≠ 0) →
    ∀ (n : ℕ) (f : T.M → Ω), 1 ≤ n → f ∈ T.Sec (k0 K k Ω) (p ^ 2 * M * n) 0 →
      IsIntegral (Algebra.adjoin (k0 K k Ω) (Set.range fun i => g i (p • X) / g 0 (p • X) * τ))
        (f X / g 0 (p • X) ^ n * τ ^ n)

def TranscendentalOverSectionRatioField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, ∃ t : Ω, Transcendental (SectionRatioField K k Ω T X) t

def GrCnt : Prop :=
  ∀ (F Ω : Type) [Field F] [PerfectField F] [Field Ω] [Algebra F Ω] (r : ℕ) (y : Fin (r + 1) → Ω)
    (t : Ω) (E1 : IntermediateField F Ω) (V : ℕ → Submodule F Ω),
    y 0 = 1 → IntermediateField.adjoin F (Set.range y) ≤ E1 →
    IntermediateField.relfinrank (IntermediateField.adjoin F (Set.range y)) E1 ≠ 0 →
    Transcendental E1 t → (∀ n, (V n : Set Ω) ⊆ E1) → (1 : Submodule F Ω) ≤ V 0 →
    (∀ a b, V a * V b ≤ V (a + b)) → Submodule.span F (Set.range y) ≤ V 1 →
    (∀ n, ∀ v ∈ V n, IsIntegral (Algebra.adjoin F (Set.range fun i => y i * t)) (v * t ^ n)) →
    ∃ κ : ℕ, ∀ n, Module.finrank F (V n) ≤
      IntermediateField.relfinrank (IntermediateField.adjoin F (Set.range y)) E1 *
        Module.finrank F ↥((Submodule.span F (Set.range y) ^ (n + κ) : Submodule F Ω))

end PadicSections.G.SectionGeneratorsGradedCount
