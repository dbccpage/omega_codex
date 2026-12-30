import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Existence
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Separability
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableFixedElement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open IntermediateField

theorem setOf_pow_card_pow_subset_constantExtensionSubfield (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (f : ℕ) (hf : 0 < f) :
    (IntermediateField.adjoin K {c : HE.Cl K | c ^ (Nat.card ka ^ f) = c} : Set (HE.Cl K)) ⊆
      (constantExtensionSubfield p K : Set (HE.Cl K)) := by
  intro x hx
  have hx' : x ∈ (IntermediateField.adjoin K {c : HE.Cl K | c ^ (Nat.card ka ^ f) = c}).toSubfield := hx
  rw [adjoin_toSubfield] at hx'
  refine (Subfield.closure_le.2 ?_) hx'
  rintro y (⟨a, rfl⟩ | hy)
  · exact constantExtensionSubfield_K a
  · apply constantExtensionSubfield_k p K
    apply Subfield.subset_closure
    have : Fintype ka := Fintype.ofFinite ka
    obtain ⟨n, -, hn⟩ := FiniteField.card ka p
    refine ⟨n * f, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero n.ne_zero (by omega)), ?_⟩
    have hy' : y ^ (Nat.card ka ^ f) = y := hy
    rw [Nat.card_eq_fintype_card, hn, ← pow_mul] at hy'
    exact hy'

theorem existsConstExtInConstClosure_holds : ExistsConstExtInConstClosure := by
  intro p hp ka K _ _ _ _ _ hK f hf
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K1, hCE, hfd, hsep, -⟩ := existsSepConstantExtension_holds p hp ka K hK f hf
  refine ⟨K1, hCE, hfd, fun z hz => ?_⟩
  set L := IntermediateField.adjoin K {c : HE.Cl K | c ^ (Nat.card ka ^ f) = c}
  apply setOf_pow_card_pow_subset_constantExtensionSubfield p hp ka K f hf
  show z ∈ L
  apply mem_of_isSeparable_of_fixingSubgroup_fixed L z
  · have h1 := Algebra.IsSeparable.isSeparable K (⟨z, hz⟩ : K1)
    have h2 : IsSeparable K z := by
      unfold IsSeparable at h1 ⊢
      rw [← minpoly.algebraMap_eq (algebraMap K1 (HE.Cl K)).injective] at h1
      exact h1
    exact h2.tower_top L
  · intro g hg
    have hgK1 : g ∈ K1.fixingSubgroup := by
      rw [hCE.2 g]
      intro c hc
      exact (mem_fixingSubgroup_iff _ _).1 hg c (subset_adjoin K _ hc)
    exact (mem_fixingSubgroup_iff _ _).1 hgK1 z hz

end FunctionFieldLFunctionRoots
end G
end PadicSections
