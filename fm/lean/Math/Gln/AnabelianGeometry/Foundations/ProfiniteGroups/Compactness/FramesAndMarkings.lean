import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace LR

open Pointwise

def LrFg (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) : Prop :=
  (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ G l m : Set G)) ∧ ∀ x : G, (∀ m, x ∈ FrattiniFrame.frattiniSeries₂ G l m) → x = 1

def FrattiniQuotientIsoLimit : Prop :=
  ∀ (De F : Type) [Group De] [TopologicalSpace De] [IsTopologicalGroup De] [CompactSpace De]
    [T2Space De] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    (l : ℕ) (nuM : ∀ m, De →* F ⧸ FrattiniFrame.frattiniSeries₂ F l m),
    LrFg De l → LrFg F l → (∀ m, Function.Surjective (nuM m)) →
    (∀ m, (nuM m).ker = FrattiniFrame.frattiniSeries₂ De l m) →
    (∀ m (g : De) (x : F), nuM (m + 1) g = QuotientGroup.mk x → nuM m g = QuotientGroup.mk x) →
    ∃ al : De ≃ₜ* F, ∀ m g, nuM m g = QuotientGroup.mk (al g)

def FrattiniConjugacyLimit : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    (l : ℕ) (I : Subgroup F) (c : F), LrFg F l → IsClosed (I : Set F) →
    (∀ m, ∃ f : F, ∀ x : F, (∃ y ∈ I, x⁻¹ * y ∈ FrattiniFrame.frattiniSeries₂ F l m) ↔
      ∃ z ∈ (Subgroup.zpowers c).topologicalClosure, x⁻¹ * (f * z * f⁻¹) ∈ FrattiniFrame.frattiniSeries₂ F l m) →
    ∃ f : F, I = MulAut.conj f • (Subgroup.zpowers c).topologicalClosure

def FrattiniConjugatorLimit : Prop :=
  ∀ (E H : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group H] [TopologicalSpace H] (π : E →* H) (l : ℕ) (De : Type) (al : De → π.ker)
    (R : De → De → Prop) (g : H), Continuous π → T2Space H → LrFg π.ker l →
    (∀ m, IsClosed (((FrattiniFrame.frattiniSeries₂ π.ker l m).map π.ker.subtype : Subgroup E) : Set E)) →
    (∀ m, ∃ e : E, π e = g ∧ ∀ σ σ', R σ σ' →
      ((al σ' : π.ker) : E)⁻¹ * (e * (al σ : E) * e⁻¹) ∈ (FrattiniFrame.frattiniSeries₂ π.ker l m).map π.ker.subtype) →
    ∃ e : E, π e = g ∧ ∀ σ σ', R σ σ' → ((al σ' : π.ker) : E) = e * (al σ : E) * e⁻¹

end LR
end G
end PadicSections
