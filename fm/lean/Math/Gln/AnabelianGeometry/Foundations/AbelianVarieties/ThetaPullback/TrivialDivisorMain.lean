import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaPullback_const : Ktf := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a ha
  rcases ha with ha | ⟨x, hx⟩
  · let l : T.Λ := ⟨a, ha⟩
    refine ⟨_, fun V y => (T.c l * Additive.toMul (T.χ l y))⁻¹,
      thetaPullback_zero_of_const p K k Ω hp hU C hC T π a (fun b => T.χv l b) _ ?_⟩
    intro V y b _ hθ
    have e1 : y + a + b = (y + b) + (l : T.M) := by simp only [l]; abel
    rw [e1, hT.o1, automorphyCharacter_map_add]
    have h1 : (T.c l : Ω) ≠ 0 := Units.ne_zero _
    have h2 : T.χv l y ≠ 0 := Units.ne_zero _
    have h3 : T.χv l b ≠ 0 := Units.ne_zero _
    have h4 : (Additive.toMul (T.χ l y) : Ωˣ).val = T.χv l y := rfl
    rw [Units.val_inv_eq_inv_val, Units.val_mul, h4]
    field_simp
  · obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨_, fun _ y => if hy : y - y₀ ∈ T.Λ then (Additive.toMul (T.χ ⟨_, hy⟩ a))⁻¹ else 1,
      thetaPullback_zero_of_const p K k Ω hp hU C hC T π a
        (fun b => T.ϑ (y₀ + a + b) / T.ϑ (y₀ + b)) _ ?_⟩
    intro V y b hV hθ
    have hmem : y - y₀ ∈ T.Λ := by
      have := (hx V).symm.trans hV
      rw [QuotientAddGroup.eq] at this
      rw [show y - y₀ = -y₀ + y by abel]
      exact this
    simp only [dif_pos hmem]
    set l : T.Λ := ⟨y - y₀, hmem⟩ with hl
    have ey : y = y₀ + (l : T.M) := by simp only [hl]; abel
    have e1 : y + b = (y₀ + b) + (l : T.M) := by rw [ey]; abel
    have e2 : y + a + b = (y₀ + b + a) + (l : T.M) := by rw [ey]; abel
    have e3 : y₀ + a + b = y₀ + b + a := by abel
    rw [e1, hT.o1] at hθ
    rw [e1, e2, hT.o1, hT.o1, e3, automorphyCharacter_map_add T l (y₀ + b) a]
    have h1 : (T.c l : Ω) ≠ 0 := Units.ne_zero _
    have h2 : T.χv l (y₀ + b) ≠ 0 := Units.ne_zero _
    have h3 : T.χv l a ≠ 0 := Units.ne_zero _
    have h0 : T.ϑ (y₀ + b) ≠ 0 := fun h0 => hθ (by rw [h0, mul_zero])
    have h4 : (Additive.toMul (T.χ l a) : Ωˣ).val = T.χv l a := rfl
    rw [Units.val_inv_eq_inv_val, h4]
    field_simp

end PadicSections.G.Mv
