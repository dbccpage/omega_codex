import Mathlib

set_option autoImplicit false

open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.JetRing₂

lemma finite_of_nilp {E A : Type} [Field E] [CommRing A] [Algebra E A] (J : Ideal A) (hJ : J.FG) (n : ℕ) (hn : J ^ n = ⊥)
    (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ J) : Module.Finite E A := by
  have key : ∀ k, ((J ^ (n - k)).restrictScalars E).FG := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.sub_zero, hn, Submodule.restrictScalars_bot]
      exact Submodule.fg_bot
    | succ k ih =>
      rcases le_or_gt n k with h | h
      · rwa [show n - (k + 1) = n - k by omega]
      obtain ⟨T, hT⟩ := hJ.pow (n := n - (k + 1))
      have hs : n - k = (n - (k + 1)) + 1 := by omega
      have hle : Submodule.span E (T : Set A) ⊔ (J ^ (n - k)).restrictScalars E =
          (J ^ (n - (k + 1))).restrictScalars E := by
        refine le_antisymm (sup_le (Submodule.span_le.2 fun x hx => ?_) fun x hx => ?_) fun x hx => ?_
        · show x ∈ J ^ (n - (k + 1))
          rw [← hT]; exact Submodule.subset_span hx
        · exact Ideal.pow_le_pow_right (by omega) hx
        · have hx' : x ∈ Submodule.span A (T : Set A) := by
            show x ∈ Ideal.span (T : Set A)
            rw [hT]; exact hx
          clear hx
          induction hx' using Submodule.span_induction with
          | mem y hy => exact Submodule.mem_sup_left (Submodule.subset_span hy)
          | zero => exact zero_mem _
          | add y z _ _ hy hz => exact add_mem hy hz
          | smul c y hy ih' =>
            obtain ⟨e, he⟩ := hres c
            have : c • y = e • y + (c - algebraMap E A e) * y := by
              rw [Algebra.smul_def e y, smul_eq_mul]; ring
            rw [this]
            refine add_mem (Submodule.smul_mem _ e ih') (Submodule.mem_sup_right ?_)
            show _ ∈ J ^ (n - k)
            rw [hs, pow_succ']
            refine Ideal.mul_mem_mul he ?_
            rw [← hT]; exact hy
      rw [← hle]
      exact (Submodule.fg_span T.finite_toSet).sup ih
  have h := key n
  rw [Nat.sub_self, pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top] at h
  exact ⟨h⟩

end ArtinGaloisProofs.JetRing₂
