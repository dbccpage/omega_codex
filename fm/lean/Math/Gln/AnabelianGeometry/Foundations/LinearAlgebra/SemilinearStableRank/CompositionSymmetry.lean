import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements

namespace PadicSections
namespace G

section
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

private lemma additive_iterate_apply_add (T : V →+ V) : ∀ (n : ℕ) (a b : V), T^[n] (a + b) = T^[n] a + T^[n] b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [Function.iterate_succ_apply, map_add]
    exact additive_iterate_apply_add T n _ _

private lemma additive_iterate_apply_zero (T : V →+ V) : ∀ (n : ℕ), T^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by
    simp only [Function.iterate_succ_apply, map_zero]
    exact additive_iterate_apply_zero T n

private lemma additive_iterate_apply_smul (T : V →+ V) (σ : RingAut k)
    (h : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∀ (n : ℕ) (c : k) (v : V), T^[n] (c • v) = (σ ^ n) c • T^[n] v
  | 0, c, v => by simp
  | n + 1, c, v => by
    simp only [Function.iterate_succ_apply, h]
    rw [additive_iterate_apply_smul T σ h n, pow_succ]
    rfl

private def semilinearIterateRange (T : V →+ V) (σ : RingAut k)
    (h : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (n : ℕ) : Submodule k V where
  carrier := Set.range (T^[n])
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, additive_iterate_apply_add T n a b⟩
  zero_mem' := ⟨0, additive_iterate_apply_zero T n⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨((σ ^ n).symm c) • a, ?_⟩
    simp only [additive_iterate_apply_smul T σ h, RingEquiv.apply_symm_apply]

private lemma range_iterate_subset_of_le (T : V →+ V) {m n : ℕ} (hmn : m ≤ n) :
    Set.range (T^[n]) ⊆ Set.range (T^[m]) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨T^[n - m] x, ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn]

private lemma exists_range_iterate_subset_stablePartSet [FiniteDimensional k V] (T : V →+ V) (σ : RingAut k)
    (h : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∃ N : ℕ, Set.range (T^[N]) ⊆ stablePartSet T := by
  let f : ℕ →o (Submodule k V)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (semilinearIterateRange T σ h n), fun m n hmn =>
      (range_iterate_subset_of_le T hmn : _)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨N, ?_⟩
  intro v hv
  refine Set.mem_iInter.2 fun i => ?_
  rcases le_total i N with hi | hi
  · exact range_iterate_subset_of_le T hi hv
  · have e := hN i hi
    have e' : semilinearIterateRange T σ h N = semilinearIterateRange T σ h i := e
    have : v ∈ semilinearIterateRange T σ h N := hv
    rw [e'] at this
    exact this

end

section
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {V' : Type} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']

private lemma finrank_span_image_le_of_semilinear (A : V →+ V') (τ : k → k) (hA : ∀ (c : k) (v : V), A (c • v) = τ c • A v)
    (X : Set V) : Module.finrank k (Submodule.span k (A '' X)) ≤ Module.finrank k (Submodule.span k X) := by
  set W := Submodule.span k X
  let b := Module.finBasis k W
  let e : Fin (Module.finrank k W) → V := fun j => (b j : V)
  have hX : X ⊆ Submodule.span k (Set.range e) := by
    intro x hx
    have h1 : (⟨x, Submodule.subset_span hx⟩ : W) ∈ Submodule.span k (Set.range b) := b.mem_span _
    have h2 := Submodule.mem_map_of_mem (f := W.subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact h2
  have himg : ∀ x ∈ Submodule.span k (Set.range e), A x ∈ Submodule.span k (Set.range (A ∘ e)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [hA]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span k (A '' X) ≤ Submodule.span k (Set.range (A ∘ e)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact himg x (hX hx)
  calc Module.finrank k (Submodule.span k (A '' X))
      ≤ Module.finrank k (Submodule.span k (Set.range (A ∘ e))) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank k W)) := finrank_range_le_card _
    _ = Module.finrank k W := Fintype.card_fin _

private lemma iterate_comp_succ_apply (A : V →+ V') (B : V' →+ V) :
    ∀ (n : ℕ) (u : V'), (A.comp B)^[n + 1] u = A ((B.comp A)^[n] (B u))
  | 0, u => rfl
  | n + 1, u => by
    rw [Function.iterate_succ_apply, iterate_comp_succ_apply A B n, Function.iterate_succ_apply]
    rfl

private lemma stableRank_comp_le_swap (τ ρ : RingAut k) (A : V →+ V') (B : V' →+ V)
    (hA : ∀ (c : k) v, A (c • v) = τ c • A v) (hB : ∀ (c : k) v, B (c • v) = ρ c • B v) :
    stableRank k (A.comp B) ≤ stableRank k (B.comp A) := by
  have hBA : ∀ (c : k) (v : V), (B.comp A) (c • v) = (τ.trans ρ) c • (B.comp A) v := by
    intro c v
    simp only [AddMonoidHom.comp_apply, hA, hB, RingEquiv.trans_apply]
  obtain ⟨N, hN⟩ := exists_range_iterate_subset_stablePartSet (B.comp A) (τ.trans ρ) hBA
  have hsub : stablePartSet (A.comp B) ⊆ A '' stablePartSet (B.comp A) := by
    intro v hv
    have hv' : v ∈ Set.range ((A.comp B)^[N + 1]) := Set.mem_iInter.1 hv (N + 1)
    obtain ⟨u, rfl⟩ := hv'
    exact ⟨_, hN ⟨B u, rfl⟩, (iterate_comp_succ_apply A B N u).symm⟩
  unfold stableRank
  calc Module.finrank k (Submodule.span k (stablePartSet (A.comp B)))
      ≤ Module.finrank k (Submodule.span k (A '' stablePartSet (B.comp A))) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
    _ ≤ _ := finrank_span_image_le_of_semilinear A τ hA _

end

theorem stableRank_swap : ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (V' : Type) [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (τ ρ : RingAut k)
    (A : V →+ V') (B : V' →+ V), (∀ (c : k) v, A (c • v) = τ c • A v) → (∀ (c : k) v, B (c • v) = ρ c • B v) →
    stableRank k (B.comp A) = stableRank k (A.comp B) := by
  intro k _ V _ _ _ V' _ _ _ τ ρ A B hA hB
  exact le_antisymm (stableRank_comp_le_swap ρ τ B A hB hA) (stableRank_comp_le_swap τ ρ A B hA hB)

end G
end PadicSections
