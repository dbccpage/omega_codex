import Mathlib

namespace PadicSections
namespace G

theorem exists_ringAut_action_of_stable {K A : Type} [Field K] [Field A] [Algebra K A] (L' : IntermediateField K A)
    (T : IntermediateField L' A) (hT : ∀ (σ : A ≃ₐ[K] A) (x : T), σ (x : A) ∈ T) :
    ∃ act : (A ≃ₐ[K] A) →* RingAut T, ∀ σ (x : T), ((act σ x : T) : A) = σ (x : A) := by
  let f : (A ≃ₐ[K] A) → RingAut T := fun σ =>
    { toFun := fun x => ⟨σ x, hT σ x⟩
      invFun := fun x => ⟨σ.symm x, by simpa using hT σ⁻¹ x⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, fun σ x => rfl⟩
  · ext x; rfl
  · intro σ τ; ext x; rfl

theorem exists_algEquiv_lift_of_intermediate {K A : Type} [Field K] [Field A] [Algebra K A] [IsAlgClosed A]
    (L' : IntermediateField K A) [Algebra.IsAlgebraic L' A] (T : IntermediateField L' A)
    (g : T ≃ₐ[L'] T) : ∃ σ : A ≃ₐ[K] A, ∀ x : T, ((g x : T) : A) = σ (x : A) := by
  have : IsAlgClosure L' A := ⟨inferInstance, inferInstance⟩
  have : Normal L' A := IsAlgClosure.normal _ _
  refine ⟨(g.liftNormal A).restrictScalars K, fun x => ?_⟩
  exact (AlgEquiv.liftNormal_commutes g A x).symm

theorem exists_algEquiv_eq_action_of_fixed {K A : Type} [Field K] [Field A] [Algebra K A] (L' : IntermediateField K A)
    (T : IntermediateField L' A) (act : (A ≃ₐ[K] A) →* RingAut T)
    (hact : ∀ σ (x : T), ((act σ x : T) : A) = σ (x : A)) (u : A ≃ₐ[K] A)
    (hu : ∀ x : L', u (x : A) = x) : ∃ g0 : T ≃ₐ[L'] T, ∀ x, act u x = g0 x := by
  refine ⟨AlgEquiv.ofRingEquiv (f := act u) (fun x => ?_), fun x => rfl⟩
  apply Subtype.ext
  rw [hact]
  exact hu x

theorem exists_algEquiv_eq_conj_action {K A : Type} [Field K] [Field A] [Algebra K A] (L' : IntermediateField K A)
    (T : IntermediateField L' A) (act : (A ≃ₐ[K] A) →* RingAut T)
    (hact : ∀ σ (x : T), ((act σ x : T) : A) = σ (x : A))
    (hL : ∀ (σ : A ≃ₐ[K] A) (x : L'), σ (x : A) ∈ L') (σ : A ≃ₐ[K] A) (g : T ≃ₐ[L'] T) :
    ∃ g' : T ≃ₐ[L'] T, ∀ x, g' x = act σ (g ((act σ).symm x)) := by
  let e : T ≃+* T := ((act σ).symm.trans g.toRingEquiv).trans (act σ)
  have hs : ∀ x : L', (act σ).symm (algebraMap L' T x) =
      algebraMap L' T ⟨σ.symm (x : A), by simpa using hL σ⁻¹ x⟩ := by
    intro x
    apply (act σ).injective
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hact]
    simp
  refine ⟨AlgEquiv.ofRingEquiv (f := e) (fun x => ?_), fun x => rfl⟩
  show act σ (g ((act σ).symm (algebraMap L' T x))) = algebraMap L' T x
  rw [hs, AlgEquiv.commutes]
  apply Subtype.ext
  rw [hact]
  simp

end G
end PadicSections
