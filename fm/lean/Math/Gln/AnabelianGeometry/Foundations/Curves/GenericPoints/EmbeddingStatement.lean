import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Existence

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def existsGenericEmbeddings : Prop := ∀ (κ₀ L : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L] (g : ℕ),
  B.IsFunField κ₀ L → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ₀ Ω)
    (t : Fin (g + 1) → Ω) (x0 : L), AlgebraicIndependent κ₀ t ∧
    Algebra.IsAlgebraic (Algebra.adjoin κ₀ (Set.range t)) Ω ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin κ₀ {x0}) L ∧
    ∃ e : Fin g → (L →ₐ[κ₀] Ω), ∀ i, e i x0 = t (Fin.castSucc i)

def independentPointsH0One : Prop := ∀ (κ₀ L Ω F : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L]
  [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra κ₀ Ω] [Algebra Ω F] [Algebra L F] (g : ℕ),
  IsConstantCompositum κ₀ L Ω F → B.IsGenus κ₀ L (g : ℤ) → ∀ (x0 : L) (v : Fin g → B.HPlace Ω F),
  AlgebraicIndependent κ₀ (fun i => vl (v i) (algebraMap L F x0)) →
  (∀ i, algebraMap L F x0 ∈ (v i).1) →
  Module.finrank Ω (B.LSp (∑ i, Finsupp.single (v i) (1 : ℤ))) = 1

theorem existsGenericPoints_of_embeddings_of_h0One (hE : existsGenericEmbeddings) (hH : independentPointsH0One) : existsGenericPoints := by
  intro κ₀ L _ _ _ _ g hL hg hg1
  obtain ⟨Ω, _, _, _, t, x0, ht, htalg, hx0, e, he⟩ := hE κ₀ L g hL
  obtain ⟨F, _, _, _, hF⟩ := curveBaseChange_existence_holds κ₀ L hL Ω
  obtain ⟨up, -, -, hθ⟩ := curveBaseChange_places_holds κ₀ L Ω F hF
  choose v hv using fun i => hθ (e i)
  have hvx : ∀ i, algebraMap L F x0 ∈ (v i).1 ∧ vl (v i) (algebraMap L F x0) = t (Fin.castSucc i) :=
    fun i => ⟨(hv i x0).1, by rw [(hv i x0).2, he i]⟩
  have hind : AlgebraicIndependent κ₀ (fun i => vl (v i) (algebraMap L F x0)) := by
    have : (fun i => vl (v i) (algebraMap L F x0)) = t ∘ Fin.castSucc := funext fun i => (hvx i).2
    rw [this]
    exact ht.comp _ (Fin.castSucc_injective _)
  exact ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hF,
    t, x0, v, ht, htalg, hx0, hvx, hH κ₀ L Ω F g hF hg x0 v hind (fun i => (hvx i).1)⟩

theorem picardDivisibilityImplication_of_genericEmbeddings (hE : existsGenericEmbeddings) (hH : independentPointsH0One) : PicardDivisibilityImplication := picardDivisibilityImplication_of_existsGenericPoints (existsGenericPoints_of_embeddings_of_h0One hE hH)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
