import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem chiPow_eq (σ : padicInertiaSubgroup p) (m : ℤ) :
    cyclotomicCharPow p σ m = ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) ^ m := by
  have h : ∀ u : ℤ_[p]ˣ, (rankOneBaseCp p).ι (u : ℤ_[p]) =
      ((Units.map ((rankOneBaseCp p).ι : ℤ_[p] →* ℂ_[p]) u : ℂ_[p]ˣ) : ℂ_[p]) := fun u => rfl
  rw [cyclotomicCharPow, h, map_zpow, Units.val_zpow_eq_zpow_val, ← h]

theorem chiPow_add (σ : padicInertiaSubgroup p) (a b : ℤ) :
    cyclotomicCharPow p σ a * cyclotomicCharPow p σ b = cyclotomicCharPow p σ (a + b) := by
  rw [cyclotomicCharPow, cyclotomicCharPow, cyclotomicCharPow, ← map_mul, ← Units.val_mul, ← zpow_add]

theorem chiPow_zero (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 0 = 1 := by
  simp [cyclotomicCharPow]

theorem chiPow_ne (σ : padicInertiaSubgroup p) (a : ℤ) : cyclotomicCharPow p σ a ≠ 0 := by
  intro h
  have := chiPow_add σ a (-a)
  rw [h, zero_mul, add_neg_cancel, chiPow_zero] at this
  exact zero_ne_one this

theorem tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (m : ℤ) (hm : m ≠ 0) (c : ℂ_[p])
    (hc : ∀ σ ∈ H, σ • c = cyclotomicCharPow p σ m * c) : c = 0 := by
  set a : padicInertiaSubgroup p → ℂ_[p] := fun σ => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) with hadef
  set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ H ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hS
  have hfix : ∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1 → σ • c = c := by
    intro σ hσ h1
    rw [hc σ hσ, chiPow_eq, h1, map_one, one_zpow, one_mul]
  have hder := (hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_zpow m (1 : ℂ_[p]) (Or.inl one_ne_zero)))
  rw [one_zpow, mul_one] at hder
  have ha : Tendsto a (𝓝[S] 1) (𝓝[≠] (1 : ℂ_[p])) := by
    refine tendsto_nhdsWithin_iff.2 ⟨AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds, ?_⟩
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    exact AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ.2
  have hlim : Tendsto (fun σ => slope (fun x : ℂ_[p] => x ^ m) 1 (a σ) * c) (𝓝[S] 1)
      (𝓝 ((m : ℂ_[p]) * c)) := (hder.comp ha).mul_const c
  have hD := hD0 H c ((m : ℂ_[p]) * c) hH hfix (by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 hlim).congr' ?_
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    dsimp only
    rw [hc σ hσ.1, chiPow_eq, slope_def_field, one_zpow, map_sub, map_one, hadef]
    congr 2
    rw [div_eq_inv_mul]
    ring)
  rcases mul_eq_zero.1 hD with h | h
  · exact absurd (Int.cast_eq_zero.1 h) hm
  · exact h

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
