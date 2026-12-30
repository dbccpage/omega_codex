import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.DivisibilityFromNorm

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem dvd_of_norm (x y : ℤ_[l]) (hx : x ≠ 0) (h : ‖y‖ ≤ ‖x‖) : ∃ q : ℤ_[l], y = x * q := by
  have hx' : (x : ℚ_[l]) ≠ 0 := fun h0 => hx (PadicInt.coe_eq_zero.mp h0)
  have hn : ‖(y : ℚ_[l]) / x‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hx')]
    exact h
  refine ⟨⟨(y : ℚ_[l]) / x, hn⟩, ?_⟩
  have e1 : ((x * ⟨(y : ℚ_[l]) / x, hn⟩ : ℤ_[l]) : ℚ_[l]) = (x : ℚ_[l]) * ((y : ℚ_[l]) / x) :=
    PadicInt.coe_mul _ _
  exact PadicInt.ext (by rw [e1]; field_simp)

theorem exists_dir (t : Fin r → ℤ_[l]) (ht : t ≠ 0) :
    ∃ (v : ℕ) (u : Fin r → ℤ_[l]) (i : Fin r), IsUnit (u i) ∧ t = (l : ℤ_[l]) ^ v • u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
  have : Nonempty (Fin r) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun k => ‖t k‖
  have hti : t i ≠ 0 := by
    intro h0
    have h1 := hi j
    rw [h0, norm_zero] at h1
    exact hj (norm_le_zero_iff.mp h1)
  choose q hq using fun k => dvd_of_norm (t i) (t k) hti (hi k)
  have hqi : q i = 1 := by
    have h2 := hq i
    have h3 : t i * q i = t i * 1 := by rw [← h2, mul_one]
    exact mul_left_cancel₀ hti h3
  refine ⟨(t i).valuation, fun k => ((PadicInt.unitCoeff hti : ℤ_[l]ˣ) : ℤ_[l]) * q k, i, ?_, ?_⟩
  · simp only [hqi, mul_one]; exact Units.isUnit _
  · funext k
    have hs := PadicInt.unitCoeff_spec hti
    simp only [Pi.smul_apply, smul_eq_mul]
    calc t k = t i * q k := hq k
      _ = (((PadicInt.unitCoeff hti : ℤ_[l]ˣ) : ℤ_[l]) * (l : ℤ_[l]) ^ (t i).valuation) * q k := by
          rw [← hs]
      _ = _ := by ring

end PadicSections.G.DivisibilityFromNorm
