import Mathlib
namespace ArtinSoluble.R.Exponent

theorem exists_cores {D V : Type} [Group D] [AddCommGroup V] {p : ℕ} (hV : ∀ v : V, p • v = 0)
    (N : Subgroup D) [hN : N.Normal] [N.FiniteIndex] (χ : D → ZMod p)
    (hχ : ∀ a ∈ N, ∀ b ∈ N, χ (a * b) = χ a + χ b) (f : D → V) (hf : ∀ n ∈ N, ∀ d, f (n * d) = f d) :
    ∃ h : D → V, (∀ a b (T : V →+ V), (∀ d, f (a * d) = T (f d)) → h (a * b) = h a + T (h b)) ∧
      (∀ n ∈ N, (∀ d, χ (d * n * d⁻¹) = 0) → h n = 0) ∧
      ∀ τ ∈ N, χ τ = 1 → (∀ d ∉ N, χ (d * τ * d⁻¹) = 0) → ∀ d, h (d * τ * d⁻¹) = f d := by
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule hV
  let _ := Fintype.ofFinite (D ⧸ N)
  have fo : ∀ a b : D, (a : D ⧸ N) = b → f a = f b := fun a b e => by
    simpa using hf (a * b⁻¹) ((QuotientGroup.eq_one_iff _).1 (by simp [e])) b
  have mem : ∀ (a : D) (q : D ⧸ N), q.out⁻¹ * a * ((a : D ⧸ N)⁻¹ * q).out ∈ N := fun a q =>
    (QuotientGroup.eq_one_iff _).1 (by simp [mul_assoc])
  refine ⟨fun a => ∑ q : D ⧸ N, χ (q.out⁻¹ * a * ((a : D ⧸ N)⁻¹ * q).out) • f q.out, ?_, ?_, ?_⟩
  · intro a b T hT
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft (a : D ⧸ N)⁻¹) (fun q => T _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [ZMod.map_smul, ← hT, fo (a * _) q.out (by simp), ← add_smul, ← hχ _ (mem _ _) _ (mem _ _)]
    simp [mul_assoc]
  · intro n hn h0
    refine Finset.sum_eq_zero fun q _ => ?_
    have := h0 q.out⁻¹
    rw [inv_inv] at this
    simp [(QuotientGroup.eq_one_iff n).2 hn, this]
  · intro τ hτ h1 h0 d
    have e : ∀ q : D ⧸ N, q.out⁻¹ * (d * τ * d⁻¹) * q.out = q.out⁻¹ * d * τ * (q.out⁻¹ * d)⁻¹ :=
      fun q => by group
    simp only [(QuotientGroup.eq_one_iff _).2 (hN.conj_mem τ hτ d), inv_one, one_mul, e]
    rw [Finset.sum_eq_single (d : D ⧸ N) (fun q _ hq => ?_) (by simp), fo _ d (by simp)]
    · have m : (d : D ⧸ N).out⁻¹ * d ∈ N := QuotientGroup.eq.1 (by simp)
      have := hχ _ (hN.conj_mem τ hτ ((d : D ⧸ N).out⁻¹ * d)) _ m
      rw [inv_mul_cancel_right, hχ _ m _ hτ, h1, add_comm] at this
      rw [← add_right_cancel this, one_smul]
    · rw [h0 _ fun H => hq (by simpa using QuotientGroup.eq.2 H), zero_smul]

end ArtinSoluble.R.Exponent
