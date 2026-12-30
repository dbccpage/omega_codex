import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical

theorem exists_adic_section {R U : Type} [CommRing R] [CommRing U] (π : R →+* U)
    (I : Ideal R) [IsAdicComplete I R] (J : Ideal U) [IsHausdorff J U]
    (hmap : ∀ k, ∀ d ∈ J ^ k, ∃ y ∈ I ^ k, π y = d) (hle : ∀ k, ∀ y ∈ I ^ k, π y ∈ J ^ k) :
    ∃ s : U → R, (∀ a, π (s a) = a) ∧ ∀ k a b, a - b ∈ J ^ k → s a - s b ∈ I ^ k := by
  classical
  let σ : (k : ℕ) → U ⧸ J ^ k → U := fun k => Function.surjInv (Ideal.Quotient.mk_surjective (I := J ^ k))
  have hσ : ∀ k (q : U ⧸ J ^ k), Ideal.Quotient.mk (J ^ k) (σ k q) = q := fun k q =>
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := J ^ k)) q
  let ρ : ℕ → U → U := fun k a => σ k (Ideal.Quotient.mk (J ^ k) a)
  have hρ : ∀ k a, ρ k a - a ∈ J ^ k := fun k a => by
    rw [← Ideal.Quotient.eq]; exact hσ k _
  have hρeq : ∀ k a b, a - b ∈ J ^ k → ρ k a = ρ k b := fun k a b h => by
    show σ k _ = σ k _
    rw [Ideal.Quotient.eq.2 h]
  let ℓ : ℕ → U → R := fun k d => if h : d ∈ J ^ k then Classical.choose (hmap k d h) else 0
  have hℓI : ∀ k d, ℓ k d ∈ I ^ k := fun k d => by
    simp only [ℓ]; split_ifs with h
    · exact (Classical.choose_spec (hmap k d h)).1
    · exact zero_mem _
  have hℓπ : ∀ k d, d ∈ J ^ k → π (ℓ k d) = d := fun k d h => by
    simp only [ℓ, dif_pos h]; exact (Classical.choose_spec (hmap k d h)).2
  have hstep : ∀ k a, ρ (k + 1) a - ρ k a ∈ J ^ k := fun k a => by
    have h1 : ρ (k + 1) a - a ∈ J ^ k := Ideal.pow_le_pow_right (Nat.le_succ k) (hρ (k + 1) a)
    have := sub_mem h1 (hρ k a)
    simpa using this
  let S : ℕ → U → R := fun N a => ℓ 0 (ρ 0 a) + ∑ k ∈ Finset.range N, ℓ k (ρ (k + 1) a - ρ k a)
  have hSπ : ∀ N a, π (S N a) = ρ N a := fun N a => by
    induction N with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hℓπ 0 _ (by simp)
    | succ N ih =>
      have e : S (N + 1) a = S N a + ℓ N (ρ (N + 1) a - ρ N a) := by
        simp only [S, Finset.sum_range_succ, add_assoc]
      rw [e, map_add, ih, hℓπ N _ (hstep N a)]; ring
  have hScau : ∀ m d a, S (m + d) a - S m a ∈ I ^ m := fun m d a => by
    induction d with
    | zero => simp
    | succ d ih =>
      have e : S (m + (d + 1)) a - S m a = (S (m + d) a - S m a) + ℓ (m + d) (ρ (m + d + 1) a - ρ (m + d) a) := by
        simp only [S, ← add_assoc, Finset.sum_range_succ]; ring
      rw [e]
      exact add_mem ih (Ideal.pow_le_pow_right (Nat.le_add_right m d) (hℓI _ _))
  have hex : ∀ a, ∃ L : R, ∀ n, S n a - L ∈ I ^ n := fun a => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := fun n => S n a) (fun {m n} hmn => by
      rw [SModEq.sub_mem]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have := hScau m d a
      have h' : S m a - S (m + d) a ∈ I ^ m := by simpa using neg_mem this
      show S m a - S (m + d) a ∈ (I ^ m • ⊤ : Submodule R R)
      rw [smul_eq_mul, Ideal.mul_top]; exact h')
    refine ⟨L, fun n => ?_⟩
    have := (SModEq.sub_mem).1 (hL n)
    rw [smul_eq_mul, Ideal.mul_top] at this
    exact this
  refine ⟨fun a => Classical.choose (hex a), fun a => ?_, fun k a b hab => ?_⟩
  · have hs := Classical.choose_spec (hex a)
    have h0 : π (Classical.choose (hex a)) - a = 0 := by
      apply IsHausdorff.haus (I := J) ‹IsHausdorff J U›
      intro n
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      have e : π (Classical.choose (hex a)) - a = (ρ n a - a) - π (S n a - Classical.choose (hex a)) := by
        rw [map_sub, hSπ]; ring
      rw [e]
      exact sub_mem (hρ n a) (hle n _ (hs n))
    exact sub_eq_zero.1 h0
  · have hS : S k a = S k b := by
      simp only [S]
      have hj : ∀ j, j ≤ k → ρ j a = ρ j b := fun j hj =>
        hρeq j a b (Ideal.pow_le_pow_right hj hab)
      rw [hj 0 (Nat.zero_le k)]
      congr 1
      refine Finset.sum_congr rfl fun j hjk => ?_
      have hjk' := Finset.mem_range.1 hjk
      rw [hj j hjk'.le, hj (j + 1) hjk']
    have ha := Classical.choose_spec (hex a) k
    have hb := Classical.choose_spec (hex b) k
    have e : Classical.choose (hex a) - Classical.choose (hex b) = (S k b - Classical.choose (hex b)) - (S k a - Classical.choose (hex a)) := by
      rw [hS]; ring
    rw [e]; exact sub_mem hb ha

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
