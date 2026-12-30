import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DerivativeIntegrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RamifiedRegularForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {C : Type} [Field C] [CharZero C] [IsAlgClosed C] {F : Type} [Field F] [Algebra (RatFunc C) F]
  [FiniteDimensional (RatFunc C) F] [Algebra C F] [IsScalarTower C (RatFunc C) F]

theorem dx_pow_succ (τ : F) (j : ℕ) : dx C F (τ ^ (j + 1)) = ((j + 1 : ℕ) : F) * τ ^ j * dx C F τ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem valuation_mul_dx_div_dx_lt_one (V : Place C F) {τ s : F} (hτ : IsUnif V τ) (hs0 : s ≠ 0) (hs : V.1.valuation s < 1) :
    dx C F s ≠ 0 ∧ V.1.valuation (s * dx C F τ / dx C F s) < 1 := by
  have hτ0 : τ ≠ 0 := hτ.1
  have hdτ : dx C F τ ≠ 0 := dx_ne_zero_of_uniformiser V hτ
  have hvτ0 : V.1.valuation τ ≠ 0 := (Valuation.ne_zero_iff _).2 hτ0
  obtain ⟨hv, -⟩ := (w63_Ord C F).1 V τ s hτ hs0
  set n := ord V s
  have hn : 0 < n := by
    by_contra hn
    push Not at hn
    have h1 : 1 ≤ V.1.valuation τ ^ n := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hvτ0) hτ.2.1.le hn
    rw [← hv] at h1
    exact absurd hs (not_lt.2 h1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  rw [hm, zpow_natCast] at hv
  set u := s / τ ^ (m + 1) with hu
  have hsu : s = τ ^ (m + 1) * u := by rw [hu]; field_simp
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_div₀, hv, map_pow, div_self (pow_ne_zero _ hvτ0)]
  have huV : u ∈ V.1 := (V.1.valuation_le_one_iff u).1 hvu.le
  set w := dx C F u / dx C F τ
  have hw : w ∈ V.1 := dx_div_dx_mem_of_isUnif V τ hτ hdτ u huV
  set δ := ((m + 1 : ℕ) : F) * u + τ * w
  have hvm : V.1.valuation (((m + 1 : ℕ) : F) * u) = 1 := by
    rw [map_mul, place_valuation_natCast_eq_one V (Nat.succ_ne_zero m), hvu, one_mul]
  have hvτw : V.1.valuation (τ * w) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff w).2 hw)).trans_lt hτ.2.1
  have hvδ : V.1.valuation δ = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hvm]; exact hvτw), hvm]
  have hδ0 : δ ≠ 0 := fun h => by rw [h, map_zero] at hvδ; exact zero_ne_one hvδ
  have hds : dx C F s = τ ^ m * dx C F τ * δ := by
    rw [hsu, Derivation.leibniz, dx_pow_succ, smul_eq_mul, smul_eq_mul]
    simp only [δ, w]
    field_simp
    ring
  have hds0 : dx C F s ≠ 0 := by
    rw [hds]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hτ0) hdτ) hδ0
  refine ⟨hds0, ?_⟩
  have e : s * dx C F τ / dx C F s = τ * u / δ := by
    rw [hds, hsu]
    field_simp
    ring
  rw [e, map_div₀, map_mul, hvu, hvδ, mul_one, div_one]
  exact hτ.2.1

theorem valuation_integral_mul_dx_mul_div_dx_lt_one (V : Place C F) {h w s : F} (hh : h ∈ V.1) (hw : w ∈ V.1) (hs0 : s ≠ 0)
    (hs : V.1.valuation s < 1) : V.1.valuation (h * dx C F w * s / dx C F s) < 1 := by
  obtain ⟨τ, hτ⟩ := exists_isUnif_thm V
  have hdτ : dx C F τ ≠ 0 := dx_ne_zero_of_uniformiser V hτ
  obtain ⟨hds0, hB⟩ := valuation_mul_dx_div_dx_lt_one V hτ hs0 hs
  have hA : dx C F w / dx C F τ ∈ V.1 := dx_div_dx_mem_of_isUnif V τ hτ hdτ w hw
  have e : h * dx C F w * s / dx C F s = h * (dx C F w / dx C F τ) * (s * dx C F τ / dx C F s) := by
    field_simp
  rw [e, map_mul]
  have hhA : V.1.valuation (h * (dx C F w / dx C F τ)) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (mul_mem hh hA)
  exact (mul_le_of_le_one_left' hhA).trans_lt hB

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
