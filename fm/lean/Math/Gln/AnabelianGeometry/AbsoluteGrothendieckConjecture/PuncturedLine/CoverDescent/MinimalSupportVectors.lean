import Mathlib

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
variable {K : Type} [Field K] {R : Type} [CommRing R] (i : K →+* R) (W : Set R) (Φ : Set (R →+* K))

def minimalSupportNormalised : Set R := {w : R | w ∈ W ∧ (∃ φ ∈ Φ, φ w = 1) ∧
  ∀ v ∈ W, (∀ φ ∈ Φ, φ w = 0 → φ v = 0) → ∃ c : K, v = i c * w}

theorem finite_minimalSupportNormalised (hf : Φ.Finite) (hi : ∀ φ ∈ Φ, ∀ c : K, φ (i c) = c) : (minimalSupportNormalised i W Φ).Finite := by
  have : Finite Φ := hf
  have h : minimalSupportNormalised i W Φ ⊆ ⋃ p : Set Φ × Φ, {w : R | w ∈ minimalSupportNormalised i W Φ ∧ p.2.1 w = 1 ∧ ∀ φ : Φ, φ ∈ p.1 ↔ φ.1 w = 0} := by
    intro w hw
    obtain ⟨φ, hφ, h1⟩ := hw.2.1
    exact Set.mem_iUnion.2 ⟨({ψ : Φ | ψ.1 w = 0}, ⟨φ, hφ⟩), hw, h1, fun _ => Iff.rfl⟩
  refine (Set.finite_iUnion fun p => Set.Subsingleton.finite ?_).subset h
  rintro w ⟨hw, h1, h2⟩ v ⟨hv, h3, h4⟩
  obtain ⟨c, hc⟩ := hw.2.2 v hv.1 fun φ hφ h0 => (h4 ⟨φ, hφ⟩).1 ((h2 ⟨φ, hφ⟩).2 h0)
  rw [hc, map_mul, h1, hi _ p.2.2, mul_one] at h3
  rw [hc, h3, map_one, one_mul]

theorem map_mem_minimalSupportNormalised (s : R ≃+* R) (σ : K ≃+* K) (hs : ∀ c : K, s (i c) = i (σ c)) (hW : ∀ w : R, w ∈ W ↔ s w ∈ W)
    (h1 : ∀ φ ∈ Φ, ∃ ψ ∈ Φ, ∀ w : R, ψ (s w) = σ (φ w)) (h2 : ∀ ψ ∈ Φ, ∃ φ ∈ Φ, ∀ w : R, ψ (s w) = σ (φ w))
    (w : R) (hw : w ∈ minimalSupportNormalised i W Φ) : s w ∈ minimalSupportNormalised i W Φ := by
  obtain ⟨hw, ⟨φ, hφ, h3⟩, h4⟩ := hw
  refine ⟨(hW w).1 hw, ?_, fun v hv h5 => ?_⟩
  · obtain ⟨ψ, hψ, h⟩ := h1 φ hφ
    exact ⟨ψ, hψ, by rw [h, h3, map_one]⟩
  · obtain ⟨u, rfl⟩ := s.surjective v
    obtain ⟨c, hc⟩ := h4 u ((hW u).2 hv) fun φ hφ h0 => by
      obtain ⟨ψ, hψ, h⟩ := h1 φ hφ
      have := h5 ψ hψ (by rw [h, h0, map_zero])
      rw [h] at this
      exact σ.map_eq_zero_iff.1 this
    exact ⟨σ c, by rw [hc, map_mul, hs]⟩

theorem minimalSupportNormalised_induction (hf : Φ.Finite) (hi : ∀ φ ∈ Φ, ∀ c : K, φ (i c) = c) (h0 : (0 : R) ∈ W)
    (hW : ∀ a ∈ W, ∀ b ∈ W, ∀ c : K, a - i c * b ∈ W) (hsep : ∀ w ∈ W, (∀ φ ∈ Φ, φ w = 0) → w = 0)
    (p : R → Prop) (p0 : p 0) (ps : ∀ a : R, ∀ x ∈ minimalSupportNormalised i W Φ, ∀ c : K, p (a - i c * x) → p a) :
    ∀ w ∈ W, p w := by
  classical
  let sp : R → ℕ := fun w => {φ ∈ Φ | φ w ≠ 0}.ncard
  have hlt : ∀ (w v : R) (φ : R →+* K), φ ∈ Φ → φ w ≠ 0 → φ v = 0 → (∀ ψ ∈ Φ, ψ w = 0 → ψ v = 0) → sp v < sp w := by
    intro w v φ hφ h1 h2 h3
    apply Set.ncard_lt_ncard _ (hf.subset fun _ h => h.1)
    refine ⟨fun ψ h => ⟨h.1, fun h' => h.2 (h3 ψ h.1 h')⟩, fun h => (h ⟨hφ, h1⟩).2 h2⟩
  have hex : ∀ (n : ℕ) (w : R), sp w = n → w ∈ W → w ≠ 0 → ∃ x ∈ minimalSupportNormalised i W Φ, ∀ ψ ∈ Φ, ψ w = 0 → ψ x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hw hw0
      obtain ⟨φ, hφ, h1⟩ : ∃ φ ∈ Φ, φ w ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (hsep w hw h)
      by_cases h : ∃ v ∈ W, v ≠ 0 ∧ φ v = 0 ∧ ∀ ψ ∈ Φ, ψ w = 0 → ψ v = 0
      · obtain ⟨v, hv, hv0, h2, h3⟩ := h
        obtain ⟨x, hx, h4⟩ := ih _ (hn ▸ hlt w v φ hφ h1 h2 h3) v rfl hv hv0
        exact ⟨x, hx, fun ψ hψ h5 => h4 ψ hψ (h3 ψ hψ h5)⟩
      · have hx : 0 - i (-(φ w)⁻¹) * w ∈ W := hW 0 h0 w hw _
        have hv : ∀ ψ ∈ Φ, ψ (0 - i (-(φ w)⁻¹) * w) = (φ w)⁻¹ * ψ w := fun ψ hψ => by
          rw [map_sub, map_mul, hi ψ hψ]; simp
        refine ⟨_, ⟨hx, ⟨φ, hφ, by rw [hv φ hφ, inv_mul_cancel₀ h1]⟩, fun v hv1 h2 => ⟨φ v, ?_⟩⟩,
          fun ψ hψ h2 => by rw [hv ψ hψ, h2, mul_zero]⟩
        by_contra h3
        refine h ⟨_, hW v hv1 _ hx (φ v), sub_ne_zero.2 h3, ?_, fun ψ hψ h4 => ?_⟩
        · rw [map_sub, map_mul, hi φ hφ, hv φ hφ, inv_mul_cancel₀ h1, mul_one, sub_self]
        · have h5 : ψ (0 - i (-(φ w)⁻¹) * w) = 0 := by rw [hv ψ hψ, h4, mul_zero]
          rw [map_sub, map_mul, h5, h2 ψ hψ h5]; simp
  have : ∀ (n : ℕ) (w : R), sp w = n → w ∈ W → p w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact p0
      obtain ⟨x, hx, h1⟩ := hex _ w rfl hw hw0
      obtain ⟨φ, hφ, h2⟩ := hx.2.1
      have h3 : φ w ≠ 0 := fun h => by rw [h1 φ hφ h] at h2; exact zero_ne_one h2
      refine ps w x hx (φ w) (ih _ (hn ▸ hlt w _ φ hφ h3 ?_ fun ψ hψ h4 => ?_) _ rfl (hW w hw x hx.1 _))
      · rw [map_sub, map_mul, hi φ hφ, h2, mul_one, sub_self]
      · rw [map_sub, map_mul, h1 ψ hψ h4, h4]; simp
  exact fun w hw => this _ w rfl hw

end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
