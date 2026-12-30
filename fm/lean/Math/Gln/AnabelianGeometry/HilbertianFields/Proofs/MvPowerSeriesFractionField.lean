import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.HilbertianMvPowerSeries

noncomputable def halfPowENat (n : ℕ∞) : NNReal := if n = ⊤ then 0 else (1 / 2) ^ n.toNat

theorem halfPowENat_top : halfPowENat ⊤ = 0 := by simp [halfPowENat]
theorem halfPowENat_coe (n : ℕ) : halfPowENat n = (1 / 2) ^ n := by simp [halfPowENat]

theorem halfPowENat_add (a b : ℕ∞) : halfPowENat (a + b) = halfPowENat a * halfPowENat b := by
  induction a using ENat.recTopCoe with
  | top => simp [halfPowENat_top]
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp [halfPowENat_top]
    | coe b => rw [← Nat.cast_add, halfPowENat_coe, halfPowENat_coe, halfPowENat_coe, pow_add]

theorem nnreal_half_lt_one : (1 / 2 : NNReal) < 1 := one_half_lt_one

theorem halfPowENat_antitone {a b : ℕ∞} (h : a ≤ b) : halfPowENat b ≤ halfPowENat a := by
  induction b using ENat.recTopCoe with
  | top => rw [halfPowENat_top]; exact bot_le
  | coe b =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [halfPowENat_coe, halfPowENat_coe]
      exact pow_le_pow_of_le_one bot_le nnreal_half_lt_one.le (by exact_mod_cast h)

theorem halfPowENat_zero : halfPowENat 0 = 1 := by simpa using halfPowENat_coe 0
theorem halfPowENat_one : halfPowENat 1 = 1 / 2 := by simpa using halfPowENat_coe 1

theorem exists_nontrivial_valuation_mvPowerSeries (A τ : Type) [CommRing A] [IsDomain A] (s : τ) : ∃ v : Valuation (MvPowerSeries τ A) NNReal,
    (∀ a, v a ≤ 1) ∧ (∀ a ≠ 0, v a ≠ 0) ∧ ∃ a ≠ 0, v a ≠ 1 := by
  have h1 : (1 : MvPowerSeries τ A).order = 0 := by
    by_contra h
    have := MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h
    simp at this
  refine ⟨{ toFun := fun f => halfPowENat f.order
            map_zero' := by rw [MvPowerSeries.order_zero, halfPowENat_top]
            map_one' := by rw [h1, halfPowENat_zero]
            map_mul' := fun f g => by rw [MvPowerSeries.order_mul, halfPowENat_add]
            map_add_le_max' := fun f g => ?_ }, fun f => ?_, fun f hf => ?_, MvPowerSeries.X s, ?_, ?_⟩
  · have h := halfPowENat_antitone (MvPowerSeries.min_order_le_add (f := f) (g := g))
    show halfPowENat (f + g).order ≤ max (halfPowENat f.order) (halfPowENat g.order)
    rcases le_total f.order g.order with h2 | h2
    · rw [min_eq_left h2] at h
      exact h.trans (le_max_left _ _)
    · rw [min_eq_right h2] at h
      exact h.trans (le_max_right _ _)
  · show halfPowENat f.order ≤ 1
    rw [← halfPowENat_zero]
    exact halfPowENat_antitone bot_le
  · show halfPowENat f.order ≠ 0
    rw [← MvPowerSeries.ne_zero_iff_order_finite.1 hf, halfPowENat_coe]
    exact pow_ne_zero _ (by norm_num)
  · intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h
    classical
    simp [MvPowerSeries.coeff_X] at this
  · show halfPowENat (MvPowerSeries.X s : MvPowerSeries τ A).order ≠ 1
    have h : 1 ≤ (MvPowerSeries.X s : MvPowerSeries τ A).order :=
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (by simp)
    have h2 := halfPowENat_antitone h
    rw [halfPowENat_one] at h2
    exact (h2.trans_lt nnreal_half_lt_one).ne

end HilbertianFields.HilbertianProofs.HilbertianMvPowerSeries

theorem HilbertianFields.HilbertianProofs.hilbertianMvPowerSeries_of_powerSeries (hS : HilbertianFields.HilbertianPowerSeries) (hI : HilbertianFields.HilbertianOfRingEquiv) : HilbertianFields.HilbertianMvPowerSeries₂ := by
  intro A σ _ _ _ _
  classical
  obtain ⟨s, t, hst⟩ := exists_pair_ne σ
  obtain ⟨v, h1, h2, h3⟩ := HilbertianFields.HilbertianProofs.HilbertianMvPowerSeries.exists_nontrivial_valuation_mvPowerSeries A {b : σ // b ≠ t} ⟨s, hst⟩
  haveI : IsDomain (MvPowerSeries {b : σ // b ≠ t} A) := NoZeroDivisors.to_isDomain _
  refine hI _ _ ⟨?_⟩ (hS _ v h1 h2 h3)
  exact IsFractionRing.ringEquivOfRingEquiv
    (((MvPowerSeries.optionEquivLeft {b : σ // b ≠ t} A).symm.trans
      (MvPowerSeries.renameEquiv A (Equiv.optionSubtypeNe t))).toRingEquiv)
