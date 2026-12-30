import Mathlib

noncomputable section

namespace PadicSections
namespace G

section
variable {L A F M T : Type} [Field L] [Field A] [Field F] [Algebra A F]
  [Algebra L F] [Field M] [Algebra F M] [Field T] (io : T →+* M)

def IsFinitelyDetermined (x : M) : Prop :=
  ∃ (sA : Finset A) (sT : Finset T), ∀ τ : M ≃+* M,
    (∀ a : L, τ (algebraMap F M (algebraMap L F a)) = algebraMap F M (algebraMap L F a)) →
    (∀ a ∈ sA, τ (algebraMap F M (algebraMap A F a)) = algebraMap F M (algebraMap A F a)) →
    (∀ t ∈ sT, τ (io t) = io t) → τ x = x

variable {io}

theorem IsFinitelyDetermined.op₂ {x y : M} (hx : IsFinitelyDetermined (L := L) (A := A) (F := F) io x)
    (hy : IsFinitelyDetermined (L := L) (A := A) (F := F) io y) (f : M → M → M)
    (hf : ∀ τ : M ≃+* M, ∀ u v, τ (f u v) = f (τ u) (τ v)) :
    IsFinitelyDetermined (L := L) (A := A) (F := F) io (f x y) := by
  classical
  obtain ⟨a1, t1, h1⟩ := hx
  obtain ⟨a2, t2, h2⟩ := hy
  refine ⟨a1 ∪ a2, t1 ∪ t2, fun τ hL hA hT => ?_⟩
  rw [hf, h1 τ hL (fun a ha => hA a (Finset.mem_union_left _ ha))
      (fun t ht => hT t (Finset.mem_union_left _ ht)),
    h2 τ hL (fun a ha => hA a (Finset.mem_union_right _ ha))
      (fun t ht => hT t (Finset.mem_union_right _ ht))]

theorem IsFinitelyDetermined.op₁ {x : M} (hx : IsFinitelyDetermined (L := L) (A := A) (F := F) io x) (f : M → M)
    (hf : ∀ τ : M ≃+* M, ∀ u, τ (f u) = f (τ u)) :
    IsFinitelyDetermined (L := L) (A := A) (F := F) io (f x) := by
  obtain ⟨a1, t1, h1⟩ := hx
  exact ⟨a1, t1, fun τ hL hA hT => by rw [hf, h1 τ hL hA hT]⟩

theorem IsFinitelyDetermined.const (x : M) (hf : ∀ τ : M ≃+* M, τ x = x) :
    IsFinitelyDetermined (L := L) (A := A) (F := F) io x :=
  ⟨∅, ∅, fun τ _ _ _ => hf τ⟩

variable (L A F io)

def FinitelyDeterminedSubfield : Subfield M where
  carrier := {x | IsFinitelyDetermined (L := L) (A := A) (F := F) io x}
  zero_mem' := IsFinitelyDetermined.const 0 (fun τ => map_zero τ)
  one_mem' := IsFinitelyDetermined.const 1 (fun τ => map_one τ)
  add_mem' := fun hx hy => IsFinitelyDetermined.op₂ hx hy (· + ·) (fun τ u v => map_add τ u v)
  mul_mem' := fun hx hy => IsFinitelyDetermined.op₂ hx hy (· * ·) (fun τ u v => map_mul τ u v)
  neg_mem' := fun hx => IsFinitelyDetermined.op₁ hx (fun u => -u) (fun τ u => map_neg τ u)
  inv_mem' := fun _ hx => IsFinitelyDetermined.op₁ hx (fun u => u⁻¹) (fun τ u => map_inv₀ τ u)

theorem isFinitelyDetermined_F (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (f : F) : IsFinitelyDetermined (L := L) (A := A) (F := F) io (algebraMap F M f) := by
  classical
  let S : Subfield F := (FinitelyDeterminedSubfield L A F io).comap (algebraMap F M)
  let I : IntermediateField A F := S.toIntermediateField (fun a =>
    ⟨{a}, ∅, fun τ _ hA _ => hA a (Finset.mem_singleton_self a)⟩)
  have hle : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ I := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨∅, ∅, fun τ hL _ _ => hL a⟩
  rw [hF] at hle
  exact hle (IntermediateField.mem_top (x := f))

theorem isFinitelyDetermined_adjoin (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (x : M) (hx : x ∈ IntermediateField.adjoin F (Set.range io)) :
    IsFinitelyDetermined (L := L) (A := A) (F := F) io x := by
  classical
  let I : IntermediateField F M := (FinitelyDeterminedSubfield L A F io).toIntermediateField
    (fun f => isFinitelyDetermined_F L A F io hF f)
  have hle : IntermediateField.adjoin F (Set.range io) ≤ I := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨t, rfl⟩
    exact ⟨∅, {t}, fun τ _ _ hT => hT t (Finset.mem_singleton_self t)⟩
  exact hle hx

theorem isFinitelyDetermined_finset (X : Finset M)
    (hX : ∀ x ∈ X, IsFinitelyDetermined (L := L) (A := A) (F := F) io x) :
    ∃ (sA : Finset A) (sT : Finset T), ∀ τ : M ≃+* M,
    (∀ a : L, τ (algebraMap F M (algebraMap L F a)) = algebraMap F M (algebraMap L F a)) →
    (∀ a ∈ sA, τ (algebraMap F M (algebraMap A F a)) = algebraMap F M (algebraMap A F a)) →
    (∀ t ∈ sT, τ (io t) = io t) → ∀ x ∈ X, τ x = x := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ∅, fun _ _ _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y X hy ih =>
    obtain ⟨a1, t1, h1⟩ := ih (fun x hx => hX x (Finset.mem_insert_of_mem hx))
    obtain ⟨a2, t2, h2⟩ := hX y (Finset.mem_insert_self y X)
    refine ⟨a1 ∪ a2, t1 ∪ t2, fun τ hL hA hT x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h2 τ hL (fun a ha => hA a (Finset.mem_union_right _ ha))
        (fun t ht => hT t (Finset.mem_union_right _ ht))
    · exact h1 τ hL (fun a ha => hA a (Finset.mem_union_left _ ha))
        (fun t ht => hT t (Finset.mem_union_left _ ht)) x hx

end

end G
end PadicSections
