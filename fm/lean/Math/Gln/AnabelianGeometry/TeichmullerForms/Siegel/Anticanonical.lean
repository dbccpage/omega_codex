import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical.Theta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable (p n) in
theorem anticanonical_expansion : ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] [Countable R] (ψ : ℚ_[p] → R)
      (θ : (n ⊕ n → ℚ_[p]) → R), IsThetaFamily ψ θ → ∀ (a b : n → ℚ_[p]) (y z : n ⊕ n → ℚ_[p]),
      letI s := withChar ψ ((descend ψ)^[3] θ) a b
      ∃ (c : ℕ) (C : ℝ), ∀ v : MulRingSeminorm R, IsNonarchimedean v → v p = (p : ℝ)⁻¹ → v s ≠ 0 →
        (∀ w, r * v (θ w) ≤ v s) → ∀ (D : Derivation ℚ R R) (k : ℕ) (M : ℝ),
          (∀ w, ‖w‖ ≤ p ^ (c + k) → v (D (θ w)) ≤ M) →
            p ^ (2 * k) * v (θ z * D (θ y) - θ y * D (θ z)) ≤ C * v s * M := by
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  have hρ := Anticanonical.one_lt_radius (p := p) 3
  obtain ⟨r, hr0, hr⟩ : ∃ r > 0, r ^ p ^ 2 = (Anticanonical.radius p 3)⁻¹ :=
    ⟨_, Real.rpow_pos_of_pos (by positivity : 0 < (Anticanonical.radius p 3)⁻¹) _,
      Real.rpow_inv_natCast_pow (by positivity) (by positivity)⟩
  refine ⟨r, ⟨hr0, lt_of_pow_lt_pow_left₀ (p ^ 2) zero_le_one (by simpa [hr] using inv_lt_one_of_one_lt₀ hρ)⟩,
    fun R _ _ _ _ ψ θ h a b y z => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a', (p : ℚ_[p]) ^ 2 • a' = a := ⟨Anticanonical.divide 1 a, by simp⟩
  obtain ⟨b, rfl⟩ := Anticanonical.divide_surjective 2 b
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ 2 ⊔ ‖a‖ ⊔ ‖b‖ ⊔ ‖y‖ ⊔ ‖z‖) (Nat.one_lt_cast.2 hp.one_lt)
  simp only [max_lt_iff, and_assoc] at hc
  obtain ⟨hc, ha, hb, hy, hz⟩ := hc
  refine ⟨c + 1, p ^ 6 / r, fun v hv hvp hs hN D k M hM => ?_⟩
  grw [Anticanonical.wronskian_le (k := k) h hv hvp (div_pos ((apply_nonneg _ _).lt_of_ne' hs) hr0)
    (fun w => (le_div_iff₀' hr0).2 (hN w)) (by rw [div_div_cancel₀ hs, hr]) hc.le ha.le hb.le D
    (fun w hw => hM w (hw.trans_eq (by ring))) hy.le hz.le, pow_mul]
  exact le_of_eq (by field_simp)

end MainClauses.AnabelianReciprocity.Forms.Siegel
