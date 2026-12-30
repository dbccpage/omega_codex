import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Descent

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

def constantCompositumSubfield (k' : IntermediateField k κ) : Subfield F :=
  Subfield.closure (Set.range (algebraMap L F) ∪ (algebraMap κ F) '' (k' : Set κ))

@[reducible] def constantCompositumAlgebraConstants (k' : IntermediateField k κ) : Algebra k' (constantCompositumSubfield (L := L) (F := F) k') :=
  RingHom.toAlgebra (RingHom.codRestrict ((algebraMap κ F).comp (algebraMap k' κ)) (constantCompositumSubfield (L := L) k')
    (fun x => Subfield.subset_closure (Or.inr ⟨(x : κ), x.2, rfl⟩)))

@[reducible] def constantCompositumAlgebraBase (k' : IntermediateField k κ) : Algebra L (constantCompositumSubfield (L := L) (F := F) k') :=
  RingHom.toAlgebra (RingHom.codRestrict (algebraMap L F) (constantCompositumSubfield (L := L) k')
    (fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)))

@[reducible] def constantCompositumAlgebraTop (k' : IntermediateField k κ) : Algebra (constantCompositumSubfield (L := L) (F := F) k') F :=
  RingHom.toAlgebra (constantCompositumSubfield (L := L) (F := F) k').subtype

theorem exists_algebraMap_not_mem_constants (h : IsConstantCompositum k L κ F) : ∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F) := by
  by_contra hc
  push Not at hc
  have hle : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
      (algebraMap κ F).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact hc f
    · exact ⟨a, rfl⟩
  rw [h.2.2.2] at hle
  obtain ⟨x, hx, -⟩ := h.2.1.2.1
  obtain ⟨a, ha⟩ := hle (Subfield.mem_top x)
  exact hx (ha ▸ isAlgebraic_algebraMap a)

end

def constantCompositumIsFunctionField : Prop := ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ]
  [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], IsConstantCompositum k L κ F →
  ∀ (k' : IntermediateField k κ), IsAlgClosed k' →
  letI := constantCompositumAlgebraConstants (L := L) (F := F) k'; letI := constantCompositumAlgebraBase (L := L) (F := F) (κ := κ) k'; letI := constantCompositumAlgebraTop (L := L) (F := F) k'
  IsConstantCompositum k L k' (constantCompositumSubfield (L := L) (F := F) k') ∧ IsConstantCompositum k' (constantCompositumSubfield (L := L) (F := F) k') κ F

def existsClosedIntermediateTrdeg : Prop := ∀ (k κ : Type) [Field k] [IsAlgClosed k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
  (m : ℕ), Algebra.trdeg k κ = ((m + 1 : ℕ) : Cardinal) → ∃ k' : IntermediateField k κ, IsAlgClosed k' ∧
    Algebra.trdeg k k' = (m : Cardinal) ∧ Algebra.trdeg k' κ = 1

theorem degZeroDivisible_descent_of_trdeg (hT : constantCompositumIsFunctionField) (hC : existsClosedIntermediateTrdeg) (m : ℕ) (hm : 1 ≤ m) :
    ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ]
    [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], IsConstantCompositum k L κ F →
    Algebra.trdeg k κ = (m : Cardinal) → ∀ n : ℕ, degZeroDivisible n κ F → degZeroDivisible n k L := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k L κ F _ _ _ _ _ _ _ _ _ _ hF htr n hDv
    have hD := degZeroDivisibleDescent_holds
    unfold degZeroDivisibleDescent ForAllConstantFieldExtensions at hD
    exact hD k L κ F hF.1 hF.2.1 (by rw [htr, Nat.cast_one]) hF.2.2.1 hF.2.2.2 (exists_algebraMap_not_mem_constants hF) n hDv
  | succ m hm ih =>
    intro k L κ F _ _ _ _ _ _ _ _ _ _ hF htr n hDv
    obtain ⟨k', hk', htr1, htr2⟩ := hC k κ m htr
    have := hk'
    let _ := constantCompositumAlgebraConstants (L := L) (F := F) k'
    let _ := constantCompositumAlgebraBase (L := L) (F := F) (κ := κ) k'
    let _ := constantCompositumAlgebraTop (L := L) (F := F) k'
    obtain ⟨h1, h2⟩ := hT k L κ F hF k' hk'
    have hD := degZeroDivisibleDescent_holds
    unfold degZeroDivisibleDescent ForAllConstantFieldExtensions at hD
    have D1 := hD k' (constantCompositumSubfield (L := L) (F := F) k') κ F h2.1 h2.2.1 htr2 h2.2.2.1 h2.2.2.2 (exists_algebraMap_not_mem_constants h2) n hDv
    exact ih k L k' (constantCompositumSubfield (L := L) (F := F) k') h1 htr1 n D1

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
