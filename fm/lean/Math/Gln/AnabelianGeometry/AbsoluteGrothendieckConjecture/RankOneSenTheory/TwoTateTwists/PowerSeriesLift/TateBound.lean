import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInertia_smul_inv (σ : padicInertiaSubgroup p) (o : ℂ_[p]) : σ • o⁻¹ = (σ • o)⁻¹ := by
  by_cases h : o = 0
  · subst h; simp [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_zero]
  have h1 : σ • o ≠ 0 := by
    intro h2; apply h; rw [← norm_eq_zero, ← AbsoluteGrothendieck.MultivariableSenOperator.TA.norm_inertia_smul σ o, h2, norm_zero]
  have h3 : σ • o⁻¹ * σ • o = 1 := by
    rw [← AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_mul₂, inv_mul_cancel₀ h, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_one]
  exact eq_inv_of_mul_eq_one_left h3

theorem isOneModPow_iff_norm_sub_one_le (ν : ℕ) (a : ℤ_[p]) : isOneModPow p ν a ↔ ‖a - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
  unfold isOneModPow
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem tate_bound_cyclotomic_twist_of_ne_zero (hp3 : 3 ≤ p) {w : ℤ} (hw : w ≠ 0) (U : Subgroup (padicInertiaSubgroup p))
    (hU : IsOpen (U : Set (padicInertiaSubgroup p))) : ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
      (∀ σ ∈ U, isOneModPow p ν (inertiaCyclotomicCharVal p σ) →
        ‖(rankOneBaseCp p).ι (((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p])) * σ • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  ·
    obtain ⟨i, hi⟩ : ∃ i : ℕ, w = -(i : ℤ) ∧ 1 ≤ i := ⟨w.natAbs, by omega, by omega⟩
    obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.tate_bound_cyclotomic_pow_openSubgroup hp3 hi.2 U hU
    refine ⟨cT, fun ν o ε hε => ?_⟩
    by_cases ho : o = 0
    · rw [ho, norm_zero]
      have := hε 1 U.one_mem (by unfold isOneModPow; simp [inertiaCyclotomicCharVal])
      have hε0 : 0 ≤ ε := (norm_nonneg _).trans this
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hε0
    have hon : 0 < ‖o‖ := norm_pos_iff.mpr ho
    have key := hcT ν o⁻¹ (ε / ‖o‖ ^ 2) (fun σ hσ hχ => ?_)
    · rw [norm_inv] at key
      have : ‖o‖ = ‖o‖ ^ 2 * ‖o‖⁻¹ := by field_simp
      rw [this]
      calc ‖o‖ ^ 2 * ‖o‖⁻¹ ≤ ‖o‖ ^ 2 * ((p : ℝ) ^ ((ν : ℝ) + cT) * (ε / ‖o‖ ^ 2)) := by gcongr
        _ = (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by field_simp
    · have h := hε σ hσ ((isOneModPow_iff_norm_sub_one_le ν _).mpr hχ)
      set u : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) with hu
      have hs : σ • o ≠ 0 := by
        intro h2; apply ho; rw [← norm_eq_zero, ← AbsoluteGrothendieck.MultivariableSenOperator.TA.norm_inertia_smul σ o, h2, norm_zero]
      have hsn : ‖σ • o‖ = ‖o‖ := AbsoluteGrothendieck.MultivariableSenOperator.TA.norm_inertia_smul σ o
      have hcu : ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * u ^ i = 1 := by
        rw [hi.1, hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
          inv_mul_cancel, Units.val_one]
      have hcn : ‖AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp (u ^ i)‖ = 1 := by
        apply AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp_norm
        rw [hu, norm_pow, PadicInt.norm_units, one_pow]
      rw [padicInertia_smul_inv]
      have e : AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp (u ^ i) * (σ • o)⁻¹ - o⁻¹ =
          - (AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp (u ^ i) * ((rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) *
            σ • o - o)) * ((σ • o)⁻¹ * o⁻¹) := by
        have : AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp (u ^ i) * (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
          rw [← AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.rankOneBaseCp_iota_eq_padicIntToCp, ← map_mul, mul_comm, hcu, map_one]
        field_simp
        linear_combination (σ • o) * this
      rw [e, norm_mul, norm_neg, norm_mul, hcn, one_mul, norm_mul, norm_inv, norm_inv, hsn]
      calc _ ≤ ε * (‖o‖⁻¹ * ‖o‖⁻¹) := by gcongr
        _ = ε / ‖o‖ ^ 2 := by field_simp
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, w = (i : ℤ) ∧ 1 ≤ i := ⟨w.natAbs, by omega, by omega⟩
    obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.tate_bound_cyclotomic_pow_openSubgroup hp3 hi.2 U hU
    refine ⟨cT, fun ν o ε hε => hcT ν o ε fun σ hσ hχ => ?_⟩
    have h := hε σ hσ ((isOneModPow_iff_norm_sub_one_le ν _).mpr hχ)
    rwa [hi.1, zpow_natCast, Units.val_pow_eq_pow_val, AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.rankOneBaseCp_iota_eq_padicIntToCp] at h

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
