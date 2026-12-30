import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open Filter Topology IsLocalRing

def sumKer {Λ A : Type} [CommRing Λ] [CommRing A] (f : Λ →+* A) {n : ℕ} (a : Fin n → A) : Submodule Λ (Fin n → Λ) where
  carrier := {d | ∑ i, a i * f (d i) = 0}
  add_mem' {d e} hd he := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at hd he ⊢
    rw [hd, he, add_zero]
  zero_mem' := by simp
  smul_mem' c d hd := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul] at hd ⊢
    calc ∑ i, a i * (f c * f (d i)) = f c * ∑ i, a i * f (d i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hd, mul_zero]

theorem mem_smul_top_of_forall {Λ : Type} [CommRing Λ] {n : ℕ} (I : Ideal Λ) (d : Fin n → Λ) (h : ∀ i, d i ∈ I) :
    d ∈ I • (⊤ : Submodule Λ (Fin n → Λ)) := by
  have e : d = ∑ i, d i • (Pi.single i (1 : Λ) : Fin n → Λ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem isClosed_sum_eq_zero {Y Λ A : Type} [TopologicalSpace Y] [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [CommRing A] (f : Λ →+* A) {n : ℕ} (a : Fin n → A) (g : Fin n → Y → Λ)
    (hg : ∀ i y (m : ℕ), ∀ᶠ y' in 𝓝 y, g i y' - g i y ∈ maximalIdeal Λ ^ m) :
    IsClosed {y | ∑ i, a i * f (g i y) = 0} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  let K := sumKer f a
  let d : Fin n → Λ := fun i => g i y
  have key : K.mkQ d ∈ ⨅ m : ℕ, maximalIdeal Λ ^ m • (⊤ : Submodule Λ ((Fin n → Λ) ⧸ K)) := by
    refine Submodule.mem_iInf _ |>.2 fun m => ?_
    have ev : ∀ᶠ y' in 𝓝 y, ∀ i, g i y' - g i y ∈ maximalIdeal Λ ^ m := eventually_all.2 fun i => hg i y m
    obtain ⟨y', hy', hz⟩ := (ev.and_frequently (mem_closure_iff_frequently.1 hy)).exists
    let d' : Fin n → Λ := fun i => g i y'
    have hd' : d' ∈ K := hz
    have hsub : d - d' ∈ maximalIdeal Λ ^ m • (⊤ : Submodule Λ (Fin n → Λ)) :=
      mem_smul_top_of_forall _ _ fun i => by
        show g i y - g i y' ∈ _
        rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hy' i)
    have e : K.mkQ d = K.mkQ (d - d') := by
      have h0 : K.mkQ d' = 0 := (Submodule.Quotient.mk_eq_zero K).2 hd'
      rw [map_sub, h0, sub_zero]
    rw [e]
    have h2 : K.mkQ (d - d') ∈ (maximalIdeal Λ ^ m • (⊤ : Submodule Λ (Fin n → Λ))).map K.mkQ := Submodule.mem_map_of_mem hsub
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono le_rfl le_top h2
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top, Submodule.mem_bot] at key
  exact (Submodule.Quotient.mk_eq_zero K).1 key

end ArtinAllFieldsProofs.RetractionZeroLocus
