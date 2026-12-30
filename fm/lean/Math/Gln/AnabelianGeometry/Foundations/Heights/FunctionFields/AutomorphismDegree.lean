import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.HeightAsDegree

namespace PadicSections
namespace G
namespace AdjoinRelativeDegree

open B Sa

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fr_adj (B : IntermediateField k L) {x : L} (hx : x ∈ B) :
    Module.finrank (IntermediateField.adjoin k ({(⟨x, hx⟩ : B)} : Set B)) B =
      (IntermediateField.adjoin k ({x} : Set L)).relfinrank B := by
  have hle : IntermediateField.adjoin k ({x} : Set L) ≤ B :=
    IntermediateField.adjoin_simple_le_iff.2 hx
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
  have hmap : (IntermediateField.adjoin k ({(⟨x, hx⟩ : B)} : Set B)).map B.val =
      IntermediateField.adjoin k ({x} : Set L) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i := (IntermediateField.equivMap (IntermediateField.adjoin k ({(⟨x, hx⟩ : B)} : Set B)) B.val).toRingEquiv.trans
    (IntermediateField.equivOfEq hmap).toRingEquiv
  let j : B ≃+* (IntermediateField.extendScalars hle) := RingEquiv.refl _
  refine Algebra.finrank_eq_of_equiv_equiv i j ?_
  ext y
  rfl

theorem fun_le [IsAlgClosed k] {A B : IntermediateField k L} (hA : IsFunField k A) (h : A ≤ B)
    (hr : A.relfinrank B ≠ 0) : IsFunField k B := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h] at hr
  have : FiniteDimensional A (IntermediateField.extendScalars h) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hr)
  have h1 : IsFunField k (IntermediateField.extendScalars h) := isFunField_of_finiteDimensional₅ hA
  let e : (IntermediateField.extendScalars h) ≃ₐ[k] B :=
    { RingEquiv.refl _ with commutes' := fun _ => rfl }
  exact isFunField_of_algEquiv e h1

theorem ht_tr_in [IsAlgClosed k] {B : IntermediateField k L} (hB : IsFunField k B) {x : L}
    (hx : x ∈ B) (htr : Transcendental k x) :
    ht k (⟨x, hx⟩ : B) = ((IntermediateField.adjoin k ({x} : Set L)).relfinrank B : ℤ) := by
  have h' : Transcendental k (⟨x, hx⟩ : B) :=
    (transcendental_algebraMap_iff (algebraMap B L).injective).1 htr
  rw [HeightTranscendentalAlgebraic.ht_tr hB h', fr_adj B hx]

theorem ht_alg_in [IsAlgClosed k] {B : IntermediateField k L} (hB : IsFunField k B) {x : L}
    (hx : x ∈ B) (hal : ¬ Transcendental k x) : ht k (⟨x, hx⟩ : B) = 0 := by
  have h' : IsAlgebraic k (⟨x, hx⟩ : B) := by
    have : IsAlgebraic k (algebraMap B L ⟨x, hx⟩) := not_not.1 hal
    exact (isAlgebraic_algebraMap_iff (algebraMap B L).injective).1 this
  exact HeightTranscendentalAlgebraic.ht_alg hB h'

end

section
variable {L : Type} [Field L] (k : Subfield L) (σ : L ≃+* L)

theorem mem_map (hk : ∀ c ∈ k, σ c ∈ k) {S T : Set L} (hST : ∀ s ∈ S, σ s ∈ T) {y : L}
    (hy : y ∈ IntermediateField.adjoin k S) : σ y ∈ IntermediateField.adjoin k T := by
  have h : (IntermediateField.adjoin k S).toSubfield ≤
      (IntermediateField.adjoin k T).toSubfield.comap σ.toRingHom := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro u (⟨c, rfl⟩ | hu)
    · show σ (c : L) ∈ IntermediateField.adjoin k T
      exact (IntermediateField.adjoin k T).algebraMap_mem ⟨σ c, hk c c.2⟩
    · exact IntermediateField.subset_adjoin k T (hST u hu)
  exact h hy

def req {A B : IntermediateField k L} (h : ∀ y, y ∈ A ↔ σ y ∈ B) : A ≃+* B where
  toFun y := ⟨σ y, (h y).1 y.2⟩
  invFun z := ⟨σ.symm z, (h _).2 (by simp)⟩
  left_inv y := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem rel_eq {A B A' B' : IntermediateField k L} (hAB : A ≤ B) (hAB' : A' ≤ B')
    (hA : ∀ y, y ∈ A ↔ σ y ∈ A') (hB : ∀ y, y ∈ B ↔ σ y ∈ B') :
    A.relfinrank B = A'.relfinrank B' := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB,
    IntermediateField.relfinrank_eq_finrank_of_le hAB']
  have hB2 : ∀ y, y ∈ IntermediateField.extendScalars hAB ↔ σ y ∈ IntermediateField.extendScalars hAB' :=
    fun y => hB y
  refine Algebra.finrank_eq_of_equiv_equiv (req k σ hA) (req k σ hB2) ?_
  ext y
  rfl

theorem tr_iff [IsAlgClosed k] (hk : ∀ c, c ∈ k ↔ σ c ∈ k) (x : L) :
    Transcendental k x ↔ Transcendental k (σ x) := by
  have key : ∀ z : L, IsAlgebraic k z ↔ z ∈ k := by
    intro z
    constructor
    · intro hz
      have hi : IsIntegral k z := hz.isIntegral
      have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
      obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k z hd
      rw [← hc]; exact c.2
    · intro hz
      exact (isAlgebraic_algebraMap (⟨z, hz⟩ : k))
  unfold Transcendental
  rw [key, key, hk]

end

end AdjoinRelativeDegree
end G
end PadicSections
