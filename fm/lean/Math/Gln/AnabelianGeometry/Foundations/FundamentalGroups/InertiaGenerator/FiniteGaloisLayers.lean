import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

section
variable {L T : Type} [Field L] [Field T] [Algebra L T] [IsGalois L T]

theorem exists_finite_galois_layer_mem (x : T) : ∃ K : IntermediateField L T,
    FiniteDimensional L K ∧ IsGalois L K ∧ x ∈ K := by
  have hx : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional L (IntermediateField.adjoin L {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  refine ⟨IntermediateField.normalClosure L (IntermediateField.adjoin L {x}) T, inferInstance, inferInstance, ?_⟩
  exact IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self L x)

theorem exists_finite_galois_layer_ge (K₁ K₂ : IntermediateField L T) [FiniteDimensional L K₁]
    [FiniteDimensional L K₂] : ∃ K : IntermediateField L T,
    FiniteDimensional L K ∧ IsGalois L K ∧ K₁ ≤ K ∧ K₂ ≤ K := by
  refine ⟨IntermediateField.normalClosure L ↥(K₁ ⊔ K₂) T, inferInstance, inferInstance, ?_, ?_⟩
  · exact le_sup_left.trans (IntermediateField.le_normalClosure _)
  · exact le_sup_right.trans (IntermediateField.le_normalClosure _)

theorem algEquiv_ext_of_finite_galois_layers (σ τ : T ≃ₐ[L] T)
    (h : ∀ K : IntermediateField L T, FiniteDimensional L K → IsGalois L K → ∀ x ∈ K, σ x = τ x) :
    σ = τ := by
  ext x
  obtain ⟨K, h1, h2, hx⟩ := exists_finite_galois_layer_mem (L := L) x
  exact h K h1 h2 x hx

theorem isClosed_of_determined_on_finite_layer (S : Set (T ≃ₐ[L] T)) (K : IntermediateField L T) [FiniteDimensional L K]
    (hS : ∀ σ σ' : T ≃ₐ[L] T, (∀ x ∈ K, σ x = σ' x) → σ ∈ S → σ' ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun g => σ⁻¹ * g) ⁻¹' (K.fixingSubgroup : Set (T ≃ₐ[L] T)), ?_, ?_, ?_⟩
  · intro g hg hS'
    apply hσ
    have hg' : σ⁻¹ * g ∈ K.fixingSubgroup := hg
    refine hS _ _ (fun x hx => ?_) hS'
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg' x hx
    change σ⁻¹ (g x) = x at this
    have h2 := congrArg σ this
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h2
    exact h2
  · exact (IntermediateField.fixingSubgroup_isOpen K).preimage (continuous_const_mul σ⁻¹)
  · change σ⁻¹ * σ ∈ K.fixingSubgroup
    rw [inv_mul_cancel]; exact K.fixingSubgroup.one_mem

theorem exists_card_aut_layer_eq_pow (l : ℕ) (hl : l.Prime)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    (K : IntermediateField L T) [FiniteDimensional L K] [IsGalois L K] :
    ∃ c : ℕ, Nat.card (K ≃ₐ[L] K) = l ^ c := by
  obtain ⟨c, hc⟩ := hN K.fixingSubgroup inferInstance (IntermediateField.fixingSubgroup_isOpen K)
  exact ⟨c, by rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_eq_fixingSubgroup_index, hc]⟩

end

end G
end PadicSections
