import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.Statements

noncomputable section

open Filter

namespace PadicSections
namespace K

universe u

def SectionInvolutionNoBranchPoint : Prop := ∀ (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  (α ι : F ≃* F) (u t : F), Continuous α → Continuous ι →
  (∀ f, α f = u * ι (α (ι.symm f)) * u⁻¹) →
  (∀ f, f * ι f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 1) : Set F)) →
  (∀ f, f⁻¹ * α f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 1) : Set F)) →
  (∀ z : F, z ^ 2 ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F) →
    z ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)) →
  t ^ 2 * u⁻¹ ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 1) : Set F) →
  ∀ f, (t * f * t⁻¹)⁻¹ * α f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)

def UltrametricNormLimitTorsion : Prop := ∀ (P : Type u) [AddCommGroup P] (J1 : AddSubgroup P) (nrm : P → ℝ)
  (x : P) (xs : ℕ → P) (M : ℕ),
  (∀ a ∈ J1, 0 ≤ nrm a) → (∀ a ∈ J1, nrm a ≤ 0 → a = 0) → (∀ a, nrm (-a) = nrm a) →
  (∀ a ∈ J1, ∀ b ∈ J1, nrm (a + b) ≤ max (nrm a) (nrm b)) →
  (∀ a ∈ J1, ∀ m : ℕ, nrm (m • a) ≤ nrm a) →
  (∀ ε > 0, ∀ᶠ i in atTop, x - xs i ∈ J1 ∧ nrm (x - xs i) < ε) →
  (∀ ε > 0, ∀ᶠ i in atTop, M • xs i ∈ J1 ∧ nrm (M • xs i) < ε) →
  M • x = 0

def KummerNormBoundGluing : Prop := ∀ (P : Type u) [AddCommGroup P] (J1 Jw : AddSubgroup P)
  (nrm : P → ℝ) (p N' e : ℕ) (r pn : ℝ) (xs : ℕ → P), 0 ≤ pn → pn ≤ r → r < 1 → 1 ≤ N' →
  (∀ a ∈ J1, 0 ≤ nrm a) →
  (∀ a ∈ J1, nrm (p • a) ≤ max (pn * nrm a) (nrm a ^ 2)) →
  (∀ a ∈ Jw, N' • a ∈ J1) → (∀ a ∈ Jw, a ∈ J1 → nrm a ≤ r) →
  (∀ k : ℕ, ∀ᶠ i in atTop, ∃ y ∈ Jw, p ^ e • xs i = p ^ k • y) →
  ∀ ε > 0, ∀ᶠ i in atTop, (N' * p ^ e) • xs i ∈ J1 ∧ nrm ((N' * p ^ e) • xs i) < ε

end K
end PadicSections

end
