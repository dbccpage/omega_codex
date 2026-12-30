import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
section
variable {P A : Type} [Group P] [AddCommGroup A] {O N : Subgroup P} {τ : P → A}
theorem l2_one (h : ∀ x ∈ N, ∀ y ∈ N, τ (x * y) = τ x + τ y) : τ 1 = 0 := by simpa using h 1 N.one_mem 1 N.one_mem
theorem l2_pow (h : ∀ x ∈ N, ∀ y ∈ N, τ (x * y) = τ x + τ y) {x} (m : x ∈ N) (k : ℕ) : τ (x ^ k) = k • τ x := by
  induction k with
  | zero => simpa using l2_one h
  | succ k i => rw [pow_succ, h _ (pow_mem m k) _ m, i, succ_nsmul]
theorem additive_map_conj_eq₄ (h : ∀ x ∈ N, ∀ y ∈ N, τ (x * y) = τ x + τ y) {x z} (m : x ∈ N) (u : z ∈ N) : τ (x * z * x⁻¹) = τ z := by
  have := h _ (mul_mem (mul_mem m u) (inv_mem m)) _ m
  rw [inv_mul_cancel_right, h _ m _ u, add_comm] at this
  exact (add_right_cancel this).symm
theorem l2_inv {ψ : P → A} {g : P} {q : ℕ} (h : ∀ x ∈ N, ∀ y ∈ N, ψ (x * y) = ψ x + ψ y) (gq : g ^ q ∈ N) (c : ∀ z ∈ N, g * z * g⁻¹ ∈ N)
    (e : ∀ z, τ z = ∑ j ∈ Finset.range q, ψ (g ^ j * z * (g ^ j)⁻¹)) (m : ℕ) : ∀ z ∈ N, τ (g ^ m * z * (g ^ m)⁻¹) = τ z := by
  induction m with
  | zero => simp
  | succ m i =>
    intro z u
    rw [show g ^ (m + 1) * z * (g ^ (m + 1))⁻¹ = g ^ m * (g * z * g⁻¹) * (g ^ m)⁻¹ by group, i _ (c z u), e, e]
    have a := Finset.sum_range_succ (fun j => ψ (g ^ j * z * (g ^ j)⁻¹)) q
    rw [Finset.sum_range_succ', additive_map_conj_eq₄ h gq u, pow_zero, inv_one, one_mul, mul_one, add_left_inj] at a
    rw [← a]
    exact Finset.sum_congr rfl fun j _ => by congr 1; group
theorem l2_add {g : P} {q : ℕ} (h : ∀ x ∈ N, ∀ y ∈ N, τ (x * y) = τ x + τ y) (gq : g ^ q ∈ N) (c : ∀ m : ℕ, ∀ z ∈ N, g ^ m * z * (g ^ m)⁻¹ ∈ N)
    (i : ∀ m : ℕ, ∀ z ∈ N, τ (g ^ m * z * (g ^ m)⁻¹) = τ z) (s : ∀ y ∈ O, ∃ m : ℕ, y * (g ^ m)⁻¹ ∈ N) :
    ∀ x ∈ O, ∀ y ∈ O, τ ((x * y) ^ q) = τ (x ^ q) + τ (y ^ q) := by
  have a : ∀ m : ℕ, ∀ z ∈ N, ∀ k : ℕ, (z * g ^ m) ^ k * ((g ^ m) ^ k)⁻¹ ∈ N ∧ τ ((z * g ^ m) ^ k * ((g ^ m) ^ k)⁻¹) = k • τ z := fun m z u k => by
    induction k with
    | zero => simpa using l2_one h
    | succ k j =>
      rw [show (z * g ^ m) ^ (k + 1) * ((g ^ m) ^ (k + 1))⁻¹ = z * (g ^ m * ((z * g ^ m) ^ k * ((g ^ m) ^ k)⁻¹) * (g ^ m)⁻¹) by
        rw [pow_succ', pow_succ' (g ^ m), mul_inv_rev]; simp only [mul_assoc]]
      exact ⟨mul_mem u (c _ _ j.1), by rw [h _ u _ (c _ _ j.1), i _ _ j.1, j.2, succ_nsmul']⟩
  have b : ∀ m : ℕ, ∀ z ∈ N, τ ((z * g ^ m) ^ q) = q • τ z + m • τ (g ^ q) := fun m z u => by
    rw [← (a m z u q).2, ← l2_pow h gq, ← h _ (a m z u q).1 _ (pow_mem gq m), ← pow_mul, ← pow_mul, mul_comm q, inv_mul_cancel_right]
  intro x u y v
  obtain ⟨m, u⟩ := s x u
  obtain ⟨m', v⟩ := s y v
  have e := b (m + m') _ (mul_mem u (c m _ v))
  have e1 := b m _ u
  have e2 := b m' _ v
  rw [inv_mul_cancel_right] at e1 e2
  rw [show x * (g ^ m)⁻¹ * (g ^ m * (y * (g ^ m')⁻¹) * (g ^ m)⁻¹) * g ^ (m + m') = x * y by group, h _ u _ (c m _ v), i _ _ v] at e
  rw [e, e1, e2, nsmul_add, add_nsmul]; abel
end
variable {p : ℕ} {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P}
theorem l2_eqv {I J : Type} {x : I → P} (σ : J ≃ I) (h : IsFreeProPOn p O x) : IsFreeProPOn p O (fun j => x (σ j)) := ⟨fun _ => h.1 _, fun D _ _ d v => by
  have := h.2 D d (fun i => v (σ.symm i))
  simpa only [σ.surjective.forall, σ.symm_apply_apply] using this⟩
theorem isFreeProPOn_reindex_iff {I X : Type} (f : I → X) (i : Function.Injective f) (s : Finset X) (m : ∀ c, c ∈ s ↔ ∃ i, f i = c) (G : X → P) :
    IsFreeProPOn p O (fun b : s => G b.1) ↔ IsFreeProPOn p O (fun i => G (f i)) := by
  let σ : I ≃ s := Equiv.ofBijective (fun j => ⟨f j, (m _).2 ⟨j, rfl⟩⟩) ⟨fun _ _ h => i (congrArg Subtype.val h), fun c => ((m _).1 c.2).imp fun _ h => Subtype.ext h⟩
  refine ⟨fun h => l2_eqv σ h, fun h => ?_⟩
  have := l2_eqv σ.symm h
  rwa [show (fun j => G (f (σ.symm j))) = fun b : s => G b.1 from funext fun j => congrArg (fun b : s => G b.1) (σ.apply_symm_apply j)] at this
end ProPGrothendieck.AbsoluteGenusZero
