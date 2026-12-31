import Mathlib
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

def FiniteFreeResolutionAux (A : Type) [CommRing A] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module A M], Prop
  | 0, M, _, _ => Module.Finite A M ∧ Module.Free A M
  | n + 1, M, _, _ => Module.Finite A M ∧
      ∃ (r : ℕ) (f : (Fin r → A) →ₗ[A] M), Function.Surjective f ∧ FiniteFreeResolutionAux A n (LinearMap.ker f)

def HasFiniteFreeResolution₂ (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) : Prop := FiniteFreeResolutionAux A n M

variable {A : Type} [CommRing A]

theorem HasFiniteFreeResolution₂.zero_iff {M : Type} [AddCommGroup M] [Module A M] :
    HasFiniteFreeResolution₂ A M 0 ↔ Module.Finite A M ∧ Module.Free A M := Iff.rfl

theorem HasFiniteFreeResolution₂.succ_iff {M : Type} [AddCommGroup M] [Module A M] {n : ℕ} :
    HasFiniteFreeResolution₂ A M (n + 1) ↔ Module.Finite A M ∧
      ∃ (r : ℕ) (f : (Fin r → A) →ₗ[A] M), Function.Surjective f ∧ HasFiniteFreeResolution₂ A (LinearMap.ker f) n := Iff.rfl

theorem HasFiniteFreeResolution₂.of_free {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Free A M] : HasFiniteFreeResolution₂ A M 0 :=
  ⟨inferInstance, inferInstance⟩

theorem HasFiniteFreeResolution₂.finite {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] (h : HasFiniteFreeResolution₂ A M n) : Module.Finite A M := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

theorem FiniteFreeResolutionAux.of_linearEquiv : ∀ {n : ℕ} {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
    (M ≃ₗ[A] N) → FiniteFreeResolutionAux A n M → FiniteFreeResolutionAux A n N
  | 0, M, N, _, _, _, _, e, ⟨h1, h2⟩ => by
    have := h1; have := h2
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | n + 1, M, N, _, _, _, _, e, ⟨hf, r, f, hs, hk⟩ => by
    have := hf
    refine ⟨Module.Finite.equiv e, r, e.toLinearMap ∘ₗ f, e.surjective.comp hs, ?_⟩
    have : LinearMap.ker (e.toLinearMap ∘ₗ f) = LinearMap.ker f := LinearEquiv.ker_comp e f
    rw [this]; exact hk

theorem HasFiniteFreeResolution₂.of_linearEquiv {n : ℕ} {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (h : HasFiniteFreeResolution₂ A M n) : HasFiniteFreeResolution₂ A N n := FiniteFreeResolutionAux.of_linearEquiv e h

theorem FiniteFreeResolutionAux.succ : ∀ {n : ℕ} {M : Type} [AddCommGroup M] [Module A M], FiniteFreeResolutionAux A n M → FiniteFreeResolutionAux A (n + 1) M
  | 0, M, _, _, ⟨hf, hfr⟩ => by
    have := hf; have := hfr
    let b := Module.Free.chooseBasis A M
    have : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
    let e : (Fin (Fintype.card (Module.Free.ChooseBasisIndex A M)) → A) ≃ₗ[A] M :=
      (LinearEquiv.funCongrLeft A A (Fintype.equivFin _)).trans b.equivFun.symm
    refine ⟨hf, _, e.toLinearMap, e.surjective, ?_⟩
    rw [LinearEquiv.ker]
    exact ⟨inferInstance, inferInstance⟩
  | n + 1, M, _, _, ⟨hf, r, f, hs, hk⟩ => ⟨hf, r, f, hs, FiniteFreeResolutionAux.succ hk⟩

theorem HasFiniteFreeResolution₂.succ {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] (h : HasFiniteFreeResolution₂ A M n) : HasFiniteFreeResolution₂ A M (n + 1) :=
  FiniteFreeResolutionAux.succ h

theorem HasFiniteFreeResolution₂.mono {m n : ℕ} (hmn : m ≤ n) {M : Type} [AddCommGroup M] [Module A M] (h : HasFiniteFreeResolution₂ A M m) :
    HasFiniteFreeResolution₂ A M n := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

end ArtinAllFieldsProofs.HomStack
