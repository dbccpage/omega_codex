import Mathlib

open Filter

namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension

theorem pure {H V T : Type} [Group H] [CommGroup T] [AddCommGroup V] [Module ℂ V] (ρ : H →* Module.End ℂ V) (δ : T →* H) (lam : V →ₗ[ℂ] ℂ)
    (Good : V → Prop) (Iw : Set H) (β : T) (b : ℂ) (hb : b ≠ 0) (hI : ∀ κ ∈ Iw, ∀ x, lam (ρ κ x) = lam x)
    (hβ : ∀ x, Good x → Good (ρ (δ β) x) ∧ lam (ρ (δ β) x) = b * lam x) (hex : ∀ x, ∃ J : ℕ, Good (ρ (δ β ^ J) x)) :
    ∃ Φ : V →ₗ[ℂ] ℂ, (∀ x, Good x → Φ x = lam x) ∧
      (∀ y : H, (∀ᶠ j : ℕ in atTop, δ β ^ j * y * (δ β ^ j)⁻¹ ∈ Iw) → ∀ x, Φ (ρ y x) = Φ x) ∧
      (∀ (t : T) (N e : ℂ), (∀ x, Good x → N * lam (ρ (δ t) x) = e * lam x) → ∀ x, N * Φ (ρ (δ t) x) = e * Φ x) := by
  set B := δ β with hB
  let s : ℕ → V → ℂ := fun j x => b⁻¹ ^ j * lam (ρ (B ^ j) x)
  have st : ∀ x J, Good (ρ (B ^ J) x) → ∀ i, Good (ρ (B ^ (J + i)) x) ∧ s (J + i) x = s J x := by
    intro x J h i
    induction i with
    | zero => exact ⟨h, rfl⟩
    | succ i ih =>
      have e : ρ (B ^ (J + (i + 1))) x = ρ B (ρ (B ^ (J + i)) x) := by
        rw [← add_assoc, pow_succ', map_mul, Module.End.mul_apply]
      obtain ⟨g1, g2⟩ := hβ _ ih.1
      refine ⟨e ▸ g1, ?_⟩
      rw [← ih.2]
      show b⁻¹ ^ (J + (i + 1)) * lam (ρ (B ^ (J + (i + 1))) x) = b⁻¹ ^ (J + i) * lam (ρ (B ^ (J + i)) x)
      rw [e, g2, ← add_assoc, pow_succ]
      field_simp
  have st' : ∀ x J, Good (ρ (B ^ J) x) → ∀ j, J ≤ j → Good (ρ (B ^ j) x) ∧ s j x = s J x := by
    intro x J h j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact st x J h i
  let Φ0 : V → ℂ := fun x => s (hex x).choose x
  have ev : ∀ x, ∀ᶠ j in atTop, Good (ρ (B ^ j) x) ∧ s j x = Φ0 x := fun x =>
    eventually_atTop.2 ⟨_, fun j hj => st' x _ (hex x).choose_spec j hj⟩
  have sadd : ∀ j x y, s j (x + y) = s j x + s j y := fun j x y => by simp only [s, map_add, mul_add]
  have ssm : ∀ j (c : ℂ) x, s j (c • x) = c * s j x := fun j c x => by simp only [s, map_smul, smul_eq_mul]; ring
  let Φ : V →ₗ[ℂ] ℂ :=
    { toFun := Φ0
      map_add' := fun x y => by
        obtain ⟨j, h1, h2, h3⟩ := ((ev x).and ((ev y).and (ev (x + y)))).exists
        rw [← h1.2, ← h2.2, ← h3.2, sadd]
      map_smul' := fun c x => by
        obtain ⟨j, h1, h2⟩ := ((ev x).and (ev (c • x))).exists
        rw [← h1.2, ← h2.2, ssm]; rfl }
  refine ⟨Φ, fun x hx => ?_, fun y hy x => ?_, fun t N e h x => ?_⟩
  · obtain ⟨j, h1⟩ := (ev x).exists
    have h0 : Good (ρ (B ^ 0) x) := by simpa using hx
    have := (st' x 0 h0 j (Nat.zero_le _)).2
    show Φ0 x = _
    rw [← h1.2, this]; simp [s]
  · obtain ⟨j, h1, h2, h3⟩ := ((ev x).and ((ev (ρ y x)).and hy)).exists
    show Φ0 _ = Φ0 _
    rw [← h1.2, ← h2.2]
    show b⁻¹ ^ j * lam (ρ (B ^ j) (ρ y x)) = b⁻¹ ^ j * lam (ρ (B ^ j) x)
    rw [← hI _ h3 (ρ (B ^ j) x), ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp
  · obtain ⟨j, h1, h2⟩ := ((ev x).and (ev (ρ (δ t) x))).exists
    show N * Φ0 _ = e * Φ0 _
    rw [← h1.2, ← h2.2]
    show N * (b⁻¹ ^ j * lam (ρ (B ^ j) (ρ (δ t) x))) = e * (b⁻¹ ^ j * lam (ρ (B ^ j) x))
    have c : ρ (B ^ j) (ρ (δ t) x) = ρ (δ t) (ρ (B ^ j) x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hB, ← map_pow, ← map_mul, ← map_mul, mul_comm]
    rw [c, mul_left_comm, h _ h1.1]; ring

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension
