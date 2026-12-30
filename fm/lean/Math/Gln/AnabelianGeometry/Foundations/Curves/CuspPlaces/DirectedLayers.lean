import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isGalois_tower : IsGalois L (twT k L A l S) := by
  haveI : ∀ j : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L j.1 :=
    fun j => j.2.2.1.to_normal
  haveI : ∀ j : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Algebra.IsSeparable L j.1 :=
    fun j => j.2.2.1.to_isSeparable
  have h1 : Normal L (twT k L A l S) := by unfold twT; infer_instance
  have h2 : Algebra.IsSeparable L (twT k L A l S) := by unfold twT; infer_instance
  exact ⟨⟩

theorem exists_layer_ge_of_finiteDimensional (M : IntermediateField L (twT k L A l S)) [FiniteDimensional L M] :
    ∃ N : IntermediateField L (twT k L A l S), grdOneLayer N ∧ M ≤ N := by
  haveI := isGalois_tower (k := k) (L := L) (A := A) (l := l) (S := S)
  refine ⟨IntermediateField.normalClosure L M (twT k L A l S), ⟨inferInstance, inferInstance⟩, ?_⟩
  exact IntermediateField.le_normalClosure M

theorem exists_layer_mem (x : twT k L A l S) :
    ∃ N : IntermediateField L (twT k L A l S), grdOneLayer N ∧ x ∈ N := by
  haveI := isGalois_tower (k := k) (L := L) (A := A) (l := l) (S := S)
  haveI : FiniteDimensional L (IntermediateField.adjoin L {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨N, hN, hle⟩ := exists_layer_ge_of_finiteDimensional (IntermediateField.adjoin L {x})
  exact ⟨N, hN, hle (IntermediateField.mem_adjoin_simple_self L x)⟩

theorem exists_layer_ge_of_layers (N₁ N₂ : IntermediateField L (twT k L A l S)) (h₁ : grdOneLayer N₁)
    (h₂ : grdOneLayer N₂) : ∃ N, grdOneLayer N ∧ N₁ ≤ N ∧ N₂ ≤ N := by
  haveI := h₁.1
  haveI := h₂.1
  obtain ⟨N, hN, hle⟩ := exists_layer_ge_of_finiteDimensional (N₁ ⊔ N₂)
  exact ⟨N, hN, le_sup_left.trans hle, le_sup_right.trans hle⟩

end G
end PadicSections
