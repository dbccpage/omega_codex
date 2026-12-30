import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.Squeeze₂

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅

theorem thetaVariety_fx_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) :
    T.IsFixedOverSubfield L 0 := fun σ _ => smul_zero σ

theorem up : PUp := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT
  obtain ⟨C, hC⟩ := hT.o13
  refine ⟨C, fun n hn => ?_⟩
  exact (hC (k0 K k Ω) n 0 (c0_of p K k Ω hp hUm).1 (thetaVariety_fx_zero T _) hn).2

theorem le_of_pow (a b C : ℕ) (hb : 1 ≤ b) (h : ∀ j : ℕ, 1 ≤ j → a ^ j ≤ C * b ^ j) : a ≤ b := by
  by_contra hab'
  have hab : b < a := not_le.mp hab'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set x : ℝ := (a : ℝ) / b - 1 with hx
  have hx0 : (1 : ℝ) / b ≤ x := by
    rw [hx, le_sub_iff_add_le, div_add_one (ne_of_gt hb'), div_le_div_iff_of_pos_right hb']
    exact_mod_cast (show 1 + b ≤ a by omega)
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx0
  obtain ⟨j, hj⟩ := exists_nat_gt ((C : ℝ) / x)
  have hj1 : 1 ≤ j + 1 := by omega
  have e1 := h (j + 1) hj1
  have e2 : ((a : ℝ) / b) ^ (j + 1) ≤ C := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast e1
  have e3 : 1 + ((j + 1 : ℕ) : ℝ) * x ≤ (1 + x) ^ (j + 1) :=
    one_add_mul_le_pow (by linarith) _
  have e4 : (1 + x) = (a : ℝ) / b := by rw [hx]; ring
  rw [e4] at e3
  have e5 : (C : ℝ) < (j : ℝ) * x := by rwa [div_lt_iff₀ hxp] at hj
  push_cast at e3
  nlinarith

theorem sq : PSq := by
  intro a b C E hb h1 h2
  have hab := le_of_pow a b C hb h1
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have := h2 1 le_rfl
      subst h0; simp at this; omega
    · exact h0
  exact le_antisymm hab (le_of_pow b a E ha h2)

end PadicSections.G.Squeeze₂
