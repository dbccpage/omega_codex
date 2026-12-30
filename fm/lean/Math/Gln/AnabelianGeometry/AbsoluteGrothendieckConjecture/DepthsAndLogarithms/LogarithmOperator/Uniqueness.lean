import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.LogarithmOperator.Defs
namespace AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
open MvPowerSeries
noncomputable section

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

theorem le_order_sub_padicInt {n : ℕ∞} {f g : MvPowerSeries (Fin h) ℤ_[p]} (hf : n ≤ f.order) (hg : n ≤ g.order) :
    n ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  exact le_trans (le_min hf (by rwa [order_neg])) min_order_le_add

theorem lo_inv (f : MvPowerSeries (Fin h) ℤ_[p]) (hf : constantCoeff f = 1) :
    ∃ g : MvPowerSeries (Fin h) ℤ_[p], f * g = 1 := by
  have : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  obtain ⟨u, rfl⟩ := this
  exact ⟨↑u⁻¹, u.mul_inv⟩

theorem lo_const_one_of {f : MvPowerSeries (Fin h) ℤ_[p]} {k : ℕ} (hk : 1 ≤ k)
    (hf : (k : ℕ∞) ≤ (f - 1).order) : constantCoeff f = 1 := by
  have := one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by exact_mod_cast hk) hf)
  rw [map_sub, map_one, sub_eq_zero] at this
  exact this

theorem lo_factor (f f' : MvPowerSeries (Fin h) ℤ_[p]) (hf : constantCoeff f = 1) :
    ∃ v : MvPowerSeries (Fin h) ℤ_[p], f' = f * (1 + v) ∧ (f' - f).order ≤ v.order := by
  obtain ⟨g, hg⟩ := lo_inv p f hf
  refine ⟨(f' - f) * g, ?_, ?_⟩
  · have : f * (1 + (f' - f) * g) = f + (f' - f) * (f * g) := by ring
    rw [this, hg]
    ring
  · exact le_trans (by simp) le_order_mul

theorem lo_c_ne (j : ℕ) (hj : 2 ≤ j) : (p : ℚ_[p]) - (p : ℚ_[p]) ^ j ≠ 0 := by
  intro e
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have e2 : ((p : ℕ) : ℚ_[p]) = ((p ^ j : ℕ) : ℚ_[p]) := by
    rw [Nat.cast_pow]
    exact sub_eq_zero.mp e
  have e3 : p = p ^ j := Nat.cast_injective e2
  have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
  nlinarith

theorem lo_M_close (hM : LM_Cut p) (f f' : MvPowerSeries (Fin h) ℤ_[p]) (hf : constantCoeff f = 1)
    (k : ℕ) (hk : 1 ≤ k) (hff : (k : ℕ∞) ≤ (f' - f).order) :
    (k : ℕ∞) ≤ (lo_M p (f'.map (lo_i p)) - lo_M p (f.map (lo_i p))).order := by
  obtain ⟨v, rfl, hv⟩ := lo_factor p f f' hf
  have hkv : (k : ℕ∞) ≤ (v.map (lo_i p)).order := by rw [lo_ord_map]; exact le_trans hff hv
  have hv0 : constantCoeff (v.map (lo_i p)) = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by exact_mod_cast hk) hkv)
  have hF : constantCoeff (f.map (lo_i p)) = 1 := by rw [constantCoeff_map, hf, map_one]
  rw [map_mul, map_add, map_one, lo_M_mul p hM _ _ hF (by rw [map_add, hv0, map_one, add_zero]),
    add_sub_cancel_left]
  have e : lo_M p (1 + v.map (lo_i p)) = (lo_M p (1 + v.map (lo_i p)) -
      ((p : ℚ_[p]) - (p : ℚ_[p]) ^ k) • v.map (lo_i p)) + ((p : ℚ_[p]) - (p : ℚ_[p]) ^ k) • v.map (lo_i p) := by
    abel
  rw [e]
  exact lo_ord_add p (le_trans (by exact_mod_cast Nat.le_succ k) (lo_M_lead p k hk _ hkv))
    (lo_ord_smul p _ hkv)

theorem lo_M_zero (v : MvPowerSeries (Fin h) ℤ_[p]) (hv : 2 ≤ v.order)
    (e : lo_M p (1 + v.map (lo_i p)) = 0) : v = 0 := by
  by_contra hne
  have hV : v.map (lo_i p) ≠ 0 := fun h0 => hne (lo_map_inj p (by rw [h0, map_zero]))
  have hfin := ne_zero_iff_order_finite.mp hV
  set j := (v.map (lo_i p)).order.toNat with hjdef
  have hoj : (v.map (lo_i p)).order = (j : ℕ∞) := hfin.symm
  have hj2 : 2 ≤ j := by
    have : (2 : ℕ∞) ≤ (j : ℕ∞) := by rw [← hoj, lo_ord_map]; exact hv
    exact_mod_cast this
  have := lo_M_lead p j (by omega) (v.map (lo_i p)) hoj.ge
  rw [e, zero_sub, order_neg, lo_ord_smul_iff p (lo_c_ne p j hj2), hoj] at this
  have := ENat.natCast_le_natCast.mp this
  omega

theorem lo_unique (hM : LM_Cut p) (f f' : MvPowerSeries (Fin h) ℤ_[p]) (hf : constantCoeff f = 1)
    (hff : 2 ≤ (f' - f).order) (e : lo_M p (f.map (lo_i p)) = lo_M p (f'.map (lo_i p))) : f' = f := by
  obtain ⟨v, rfl, hv⟩ := lo_factor p f f' hf
  have h2 : 2 ≤ v.order := le_trans hff hv
  have hv0 : constantCoeff (v.map (lo_i p)) = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (by rw [lo_ord_map]; exact h2))
  have hF : constantCoeff (f.map (lo_i p)) = 1 := by rw [constantCoeff_map, hf, map_one]
  rw [map_mul, map_add, map_one, lo_M_mul p hM _ _ hF (by rw [map_add, hv0, map_one, add_zero]),
    left_eq_add] at e
  rw [lo_M_zero p v h2 e, add_zero, mul_one]

end
end AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
