import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.AutomorphyFactor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaZeroSpecialisation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_add (T : ThetaVarietyData K Ω) {r : ℕ} (v w : Fin r → ℤ) (X : Fin r → T.M) :
    T.intLinearCombination (v + w) X = T.intLinearCombination v X + T.intLinearCombination w X := by
  unfold ThetaVarietyData.intLinearCombination
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_smul]

theorem intLinearCombination_single (T : ThetaVarietyData K Ω) {r : ℕ} (i : Fin r) (X : Fin r → T.M) :
    T.intLinearCombination (Pi.single i 1) X = X i := by
  unfold ThetaVarietyData.intLinearCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem to_mul (s : Sp Ω) {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, e⟩ := h
  obtain ⟨ha', e'⟩ := h'
  refine ⟨s.w.mul_mem _ _ ha ha', ?_⟩
  have : (⟨a * a', s.w.mul_mem _ _ ha ha'⟩ : s.w) = ⟨a, ha⟩ * ⟨a', ha'⟩ := rfl
  rw [this, map_mul, e, e']

theorem to_inv (s : Sp Ω) {a b : Ω} (h : s.SpecializesTo₂ a b) (hb : b ≠ 0) : s.SpecializesTo₂ a⁻¹ b⁻¹ := by
  obtain ⟨ha, e⟩ := h
  have hu : IsUnit (⟨a, ha⟩ : s.w) := by
    have := s.loc
    exact (isUnit_map_iff s.ρ _).1 (by rw [e]; exact Ne.isUnit hb)
  obtain ⟨u, hu'⟩ := hu
  have ha0 : a ≠ 0 := by
    intro h0; apply hb; rw [← e]
    have : (⟨a, ha⟩ : s.w) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hinv : a⁻¹ ∈ s.w := by
    have : ((u⁻¹ : (s.w)ˣ) : s.w).1 = a⁻¹ := by
      have h1 : ((u : s.w) : Ω) * ((u⁻¹ : (s.w)ˣ) : s.w) = 1 := by
        rw [← Subring.coe_mul, Units.mul_inv]; rfl
      rw [hu'] at h1
      exact (eq_inv_of_mul_eq_one_right h1)
    rw [← this]; exact (((u⁻¹ : (s.w)ˣ) : s.w)).2
  refine ⟨hinv, ?_⟩
  have h2 : (⟨a, ha⟩ : s.w) * ⟨a⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [ha0])
  have h3 := congrArg s.ρ h2
  rw [map_mul, map_one, e] at h3
  exact (eq_inv_of_mul_eq_one_right h3)

theorem to_div (s : Sp Ω) {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') (hb : b' ≠ 0) :
    s.SpecializesTo₂ (a / a') (b / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact to_mul s h (to_inv s h' hb)

theorem zero_red {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (Z : T.M)
    (hZ : T.ϑ Z = 0) : T.ϑ (T.red s Z) = 0 := by
  obtain ⟨Q, Q', -, -, hQ⟩ := (hT.o7 1 ![Z]).2 s hs
  have h1 := hQ (Pi.single 0 1)
  rw [intLinearCombination_single, intLinearCombination_single] at h1
  simp only [Matrix.cons_val_zero] at h1
  rw [hZ, zero_div] at h1
  obtain ⟨h0, e⟩ := h1
  have : (⟨0, h0⟩ : s.w) = 0 := rfl
  rw [this, map_zero] at e
  have := e.symm
  rw [div_eq_zero_iff] at this
  exact this.resolve_right (Units.ne_zero _)

end ThetaZeroSpecialisation

end PadicSections.G.Mv
