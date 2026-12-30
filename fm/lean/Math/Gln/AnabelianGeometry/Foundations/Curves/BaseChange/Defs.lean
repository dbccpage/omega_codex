import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def IsConstantCompositum (k L κ F : Type) [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
    [Algebra κ F] [Algebra L F] : Prop :=
  B.IsFunField k L ∧ B.IsFunField κ F ∧
    (∀ a : k, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) ∧
    Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤

def ExistsConstantCompositum : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], B.IsFunField k L →
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra k κ], ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : Algebra L F),
    IsConstantCompositum k L κ F

def BaseChangePlacesAndDivisors : Prop := ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], IsConstantCompositum k L κ F →
  ∃ up : B.HPlace k L → B.HPlace κ F, (∀ x : B.HPlace k L, (up x).1.comap (algebraMap L F) = x.1) ∧
    (∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f)) ∧
    ∀ e : L →ₐ[k] κ, ∃ θ : B.HPlace κ F, ∀ f : L, algebraMap L F f ∈ θ.1 ∧ vl θ (algebraMap L F f) = e f

def BaseChangeGenusInvariant : Prop := ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], IsConstantCompositum k L κ F →
  ∀ g : ℤ, B.IsGenus k L g → B.IsGenus κ F g

theorem fEx0_of_parts (ha : ExistsConstantCompositum) (hb : BaseChangePlacesAndDivisors) (hc : BaseChangeGenusInvariant) : FunctionFieldBaseChange₂ := by
  intro k L _ _ _ _ g hL hg κ _ _ _
  obtain ⟨F, iF, aκ, aL, hF⟩ := ha k L hL κ
  obtain ⟨up, h1, h2, h3⟩ := hb k L κ F hF
  exact ⟨F, iF, aκ, aL, up, hF.2.1, hc k L κ F hF g hg, hF.2.2.1, hF.2.2.2, h1, h2, h3⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
