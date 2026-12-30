import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.FreenessCriterion
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.SyzygyDepth
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2
open IsLocalRing RingTheory.Sequence

def HasFiniteFreeResolution₃ (A : Type) [CommRing A] : (M : Type) → [AddCommGroup M] → [Module A M] → ℕ → Prop
  | M, _, _, 0 => Module.Finite A M ∧ Module.Free A M
  | M, _, _, n + 1 => ∃ (r : ℕ) (f : (Fin r → A) →ₗ[A] M), Function.Surjective f ∧
      HasFiniteFreeResolution₃ A (LinearMap.ker f) n

variable {A : Type} [CommRing A]

theorem HasFiniteFreeResolution₃.zero_iff {M : Type} [AddCommGroup M] [Module A M] :
    HasFiniteFreeResolution₃ A M 0 ↔ Module.Finite A M ∧ Module.Free A M := by
  rw [HasFiniteFreeResolution₃]

theorem HasFiniteFreeResolution₃.succ_iff {M : Type} [AddCommGroup M] [Module A M] (n : ℕ) :
    HasFiniteFreeResolution₃ A M (n + 1) ↔ ∃ (r : ℕ) (f : (Fin r → A) →ₗ[A] M), Function.Surjective f ∧
      HasFiniteFreeResolution₃ A (LinearMap.ker f) n := by
  rw [HasFiniteFreeResolution₃]

theorem HasFiniteFreeResolution₃.finite {M : Type} [AddCommGroup M] [Module A M] {n : ℕ} (h : HasFiniteFreeResolution₃ A M n) :
    Module.Finite A M := by
  cases n with
  | zero => exact (HasFiniteFreeResolution₃.zero_iff.mp h).1
  | succ n =>
    obtain ⟨r, f, hf, _⟩ := (HasFiniteFreeResolution₃.succ_iff n).mp h
    exact Module.Finite.of_surjective f hf

theorem isWeaklyRegular_pi {l : List A} (h : IsWeaklyRegular A l) (r : ℕ) :
    IsWeaklyRegular (Fin r → A) l := by
  have h2 := h.isWeaklyRegular_rTensor (M₂ := Fin r → A)
  exact (LinearEquiv.isWeaklyRegular_congr (TensorProduct.lid A (Fin r → A)) l).mp h2

theorem isWeaklyRegular_take {M : Type} [AddCommGroup M] [Module A M] {l : List A}
    (h : IsWeaklyRegular M l) (k : ℕ) : IsWeaklyRegular M (l.take k) := by
  have : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  rw [this, isWeaklyRegular_append_iff] at h
  exact h.1

theorem finiteFreeResolution_of_isWeaklyRegular [IsNoetherianRing A] [IsLocalRing A] (l : List A)
    (hl : Ideal.ofList l = maximalIdeal A) (hr : IsWeaklyRegular A l)
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] : HasFiniteFreeResolution₃ A M l.length := by
  have P : ∀ i, i ≤ l.length → ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      IsWeaklyRegular M (l.take (l.length - i)) → HasFiniteFreeResolution₃ A M i := by
    intro i
    induction i with
    | zero =>
      intro _ M _ _ _ h
      rw [Nat.sub_zero, List.take_length] at h
      exact HasFiniteFreeResolution₃.zero_iff.mpr ⟨inferInstance, free_of_isWeaklyRegular l hl h⟩
    | succ i ih =>
      intro hi M _ _ _ h
      obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
      have hK : IsWeaklyRegular (LinearMap.ker f) (l.take (l.length - i)) := by
        refine isWeaklyRegular_ker _ f hf (isWeaklyRegular_pi (isWeaklyRegular_take hr _) r) ?_
        rw [List.dropLast_eq_take, List.take_take, List.length_take]
        convert h using 2
        omega
      exact (HasFiniteFreeResolution₃.succ_iff i).mpr ⟨r, f, hf, ih (by omega) _ hK⟩
  have := P l.length le_rfl M (by simp)
  exact this

end ArtinAllFieldsProofs.RRegular2
