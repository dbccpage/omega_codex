import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.ResidueExpansion

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem residue_simple_pole_eq_order_mul_value (b : Place k F) {t τ g : F} (ht : IsUnif b t) (hτ0 : τ ≠ 0) (hτ : b.1.valuation τ < 1)
    (hg : g / dx k F t * t ∈ b.1) :
    ∃ n : ℕ, 0 < n ∧ b.1.valuation (g * τ / dx k F τ - algebraMap k F (placeResidue b g / n)) < 1 := by
  have hdx := dx_ne_zero_of_uniformiser b ht
  have ht0 : t ≠ 0 := ht.1
  have htm : t ∈ b.1 := (b.1.valuation_le_one_iff _).1 ht.2.1.le
  have hvt : b.1.valuation t ≠ 0 := by simpa using ht0
  have hdτ : dx k F τ ≠ 0 := fun h =>
    not_valuation_lt_one_of_isAlgebraic b hτ0 (isAlgebraic_of_dx_eq_zero h) hτ
  obtain ⟨hv, -⟩ := (FunctionFieldAdelesRiemannRoch.w63_Ord k F).1 b t τ ht hτ0
  set m := FunctionFieldAdelesRiemannRoch.ord b τ with hmdef
  set u := τ / t ^ m with hudef
  have htm0 : t ^ m ≠ 0 := zpow_ne_zero m ht0
  have hτu : τ = t ^ m * u := by rw [hudef]; field_simp
  have hu1 : b.1.valuation u = 1 := by
    rw [hudef, map_div₀, map_zpow₀, hv, div_self (zpow_ne_zero _ hvt)]
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  have huV : u ∈ b.1 := (b.1.valuation_le_one_iff _).1 hu1.le
  have huinv : u⁻¹ ∈ b.1 := (b.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hu1, inv_one])
  have hm : 0 < m := by
    by_contra hm
    push Not at hm
    obtain ⟨j, hj⟩ : ∃ j : ℕ, -m = j := ⟨(-m).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hin : τ⁻¹ ∈ b.1 := by
      rw [hτu, mul_inv, ← zpow_neg, hj, zpow_natCast]
      exact mul_mem (pow_mem htm j) huinv
    have h1 : b.1.valuation τ * b.1.valuation τ⁻¹ < 1 :=
      calc b.1.valuation τ * b.1.valuation τ⁻¹ ≤ b.1.valuation τ * 1 :=
            mul_le_mul_right ((b.1.valuation_le_one_iff _).2 hin) _
        _ < 1 := by rwa [mul_one]
    rw [← map_mul, mul_inv_cancel₀ hτ0, map_one] at h1
    exact lt_irrefl _ h1
  have hlog := dlog_logDeriv (dx k F) ht0 hu0 m
  rw [← hτu] at hlog
  set r := t * (dx k F u / dx k F t * u⁻¹) with hrdef
  have hw : dx k F u / dx k F t * u⁻¹ ∈ b.1 := mul_mem (dx_div_dx_uniformiser_mem b ht huV) huinv
  have hr : b.1.valuation r < 1 := by
    rw [hrdef, map_mul]
    calc b.1.valuation t * b.1.valuation (dx k F u / dx k F t * u⁻¹)
        ≤ b.1.valuation t * 1 := mul_le_mul_right ((b.1.valuation_le_one_iff _).2 hw) _
      _ < 1 := by rw [mul_one]; exact ht.2.1
  have hrel : g * τ / dx k F τ * ((m : F) + r) = g / dx k F t * t := by
    have e : (m : F) + r = dx k F τ / τ * (t / dx k F t) := by
      rw [hlog, hrdef]
      field_simp
    rw [e]
    field_simp
  obtain ⟨c, hc⟩ := exists_value_thm b hg
  have hres : placeResidue b g = c := by
    have e : g = g / dx k F t * t * dx k F t / t := by field_simp
    calc placeResidue b g = placeResidue b (g / dx k F t * t * dx k F t / t) := by rw [← e]
      _ = c := resF_mul_dlog_uniformiser b ht hc
  refine ⟨m.toNat, by omega, ?_⟩
  have hmk : ((m.toNat : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmF : (m : F) = algebraMap k F ((m.toNat : ℕ) : k) := by
    rw [map_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]
  have hmv : b.1.valuation (m : F) = 1 := by rw [hmF]; exact places_val_const b hmk
  have hmr : b.1.valuation ((m : F) + r) = 1 := by
    have := Valuation.map_add_eq_of_lt_right b.1.valuation (x := r) (y := (m : F)) (by rw [hmv]; exact hr)
    rwa [add_comm, hmv] at this
  have hmr0 : (m : F) + r ≠ 0 := fun h0 => by rw [h0, map_zero] at hmr; exact zero_ne_one hmr
  rw [hres]
  have hγ : algebraMap k F (c / ((m.toNat : ℕ) : k)) * (m : F) = algebraMap k F c := by
    rw [hmF, ← map_mul, div_mul_cancel₀ _ hmk]
  have key : g * τ / dx k F τ - algebraMap k F (c / ((m.toNat : ℕ) : k)) =
      ((g / dx k F t * t - algebraMap k F c) - algebraMap k F (c / ((m.toNat : ℕ) : k)) * r) /
        ((m : F) + r) := by
    rw [eq_div_iff hmr0, sub_mul, hrel, mul_add, hγ]
    ring
  rw [key, map_div₀, hmr, div_one]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc ?_)
  rw [map_mul]
  calc b.1.valuation (algebraMap k F (c / ((m.toNat : ℕ) : k))) * b.1.valuation r
      ≤ 1 * b.1.valuation r :=
        mul_le_mul_left ((b.1.valuation_le_one_iff _).2 (algebraMap_mem_place₂ b _)) _
    _ < 1 := by rw [one_mul]; exact hr

end
end
end AbsoluteGrothendieck.TowerFormsPoints.S8
