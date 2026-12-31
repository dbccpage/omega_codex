import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.GaloisLemmas

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR IntermediateField

instance isGalois_sigmaTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) : IsGalois L (sgT k L A Si S) := isGalois_sgT k L A Si S

theorem fixedLayer_le_sgT {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {Si : Set ℕ} {S : Set (HPlace k L)} (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    sigmaFixedLayer k L A Si S N ≤ sgT k L A Si S := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem fixes_fixedLayer_iff_restrictNormal_mem {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {Si : Set ℕ} {S : Set (HPlace k L)} (N : Subgroup (sigmaGaloisGroup k L A Si S))
    (hNo : IsOpen (N : Set (sigmaGaloisGroup k L A Si S))) (h : A ≃ₐ[L] A) :
    (∀ y ∈ sigmaFixedLayer k L A Si S N, h y = y) ↔ h.restrictNormal (sgT k L A Si S) ∈ N := by
  constructor
  · intro hy
    have hcl : IsClosed (N : Set (sigmaGaloisGroup k L A Si S)) := Subgroup.isClosed_of_isOpen N hNo
    have key := InfiniteGalois.fixingSubgroup_fixedField (k := L) (K := sgT k L A Si S) ⟨N, hcl⟩
    have hmem : h.restrictNormal (sgT k L A Si S) ∈ (IntermediateField.fixedField N).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro t ht
      apply Subtype.ext
      have h1 := AlgEquiv.restrictNormal_commutes h (sgT k L A Si S) t
      exact h1.trans (hy _ ⟨t, ht, rfl⟩)
    have key' : (IntermediateField.fixedField N).fixingSubgroup = N := key
    rw [key'] at hmem
    exact hmem
  · intro hg y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have h1 := AlgEquiv.restrictNormal_commutes h (sgT k L A Si S) t
    have h2 := (IntermediateField.mem_fixedField_iff _ _).1 ht _ hg
    rw [h2] at h1
    exact h1.symm

end ProSigmaTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR IntermediateField

theorem normal_of_isAlgClosed_of_isAlgebraic (L A : Type) [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] : Normal L A := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.normal L A

theorem apply_mem_of_normal₂ {K A : Type} [Field K] [Field A] [Algebra K A] (E : IntermediateField K A)
    [Normal K E] (τ : A ≃ₐ[K] A) : ∀ y ∈ E, τ y ∈ E := by
  intro y hy
  have h1 := AlgEquiv.restrictNormal_commutes τ E ⟨y, hy⟩
  change τ ((algebraMap E A) ⟨y, hy⟩) ∈ E
  rw [← h1]
  exact (τ.restrictNormal E ⟨y, hy⟩).2

def algEquivOverIntermediateField {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (u : A ≃ₐ[L] A) (hu : ∀ y ∈ E, u y = y) : A ≃ₐ[E] A :=
  AlgEquiv.ofRingEquiv (f := u.toRingEquiv) (fun y => hu y y.2)

theorem algEquivOverIntermediateField_apply {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (u : A ≃ₐ[L] A) (hu : ∀ y ∈ E, u y = y) (x : A) : algEquivOverIntermediateField E u hu x = u x := rfl

theorem algEquivOverIntermediateField_pow {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (u : A ≃ₐ[L] A) (hu : ∀ y ∈ E, u y = y) (n : ℕ) (x : A) :
    (algEquivOverIntermediateField E u hu ^ n) x = (u ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl

theorem pow_finrank_apply_eq_of_fixes_base {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (u : A ≃ₐ[L] A) (hu : ∀ y ∈ E, u y = y) (M : IntermediateField E A) [FiniteDimensional E M]
    [IsGalois E M] : ∀ x ∈ M, (u ^ Module.finrank E M) x = x := fun x hx => by
  rw [← algEquivOverIntermediateField_pow E u hu]
  exact pow_finrank_apply_eq_of_isGalois M _ x hx

theorem apply_mem_of_normal_of_fixes_base {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (u : A ≃ₐ[L] A) (hu : ∀ y ∈ E, u y = y) (M : IntermediateField E A) [Normal E M] :
    ∀ x ∈ M, u x ∈ M := fun x hx => apply_mem_of_normal₂ M (algEquivOverIntermediateField E u hu) x hx

end ProSigmaTower
end G
end PadicSections
