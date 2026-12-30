import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.NormsAndFiniteness.GaussNormMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationMonomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.LogarithmEstimates

namespace AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

theorem logarithmOrderOne_of_prime (p : ℕ) [Fact p.Prime] : LogarithmProperties p := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨p, hp, fun h k j => ⟨⟨logOneAddX_mem_tateAlgebra p (torsionRadius_pos (p := p) k).le (torsionRadius_lt_one (p := p) k) j,
    polyradiusGaussNorm_le_of_forall_le (by positivity) fun t => ?_⟩, fun z hz => ?_, fun y => ?_⟩⟩
  · rw [coeff_logOneAddX]
    split_ifs with ht
    · obtain ⟨n, hn⟩ : ∃ n, t j = n := ⟨_, rfl⟩
      rw [hn] at ht ⊢
      have h0 : (0 : ℝ) < ‖(n : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 ht.2.ne')
      rw [ht.1, Finsupp.prod_single_index (by simp), norm_div, norm_pow, norm_neg, norm_one, one_pow,
        div_mul_eq_mul_div, one_mul, div_le_iff₀ h0, ← pow_succ']
      exact AbsoluteGrothendieck.TransportRankOne.Div.torsionPointRadius_pow_le_key k ht.2.ne'
    · rw [norm_zero, zero_mul]
      positivity
  · rw [evalCpPowerSeries_logOneAddX p j z ((torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z j) (hz j)).trans_lt (torsionRadius_lt_one (p := p) k))]
    exact log_tors p k (hz j)
  · rw [directionalDerivation_logOneAddX, smul_eq_C_mul, mul_one]

theorem gaussNormBound_one_add_X (m : Fin h) : HasTateGaussNormLe p k (1 + X m : MvPowerSeries (Fin h) ℂ_[p]) 1 :=
  nm_add gaussNormBound_one ⟨tate_X p _ m, by
    rw [polyradiusGaussNorm_X fun _ => torsionRadius_pos (p := p) k]
    exact (torsionRadius_lt_one (p := p) k).le⟩

theorem gaussNormBound_pow_of_le_one {f : MvPowerSeries (Fin h) ℂ_[p]} (H : HasTateGaussNormLe p k f 1) (n : ℕ) : HasTateGaussNormLe p k (f ^ n) 1 := by
  induction n with
  | zero => simpa using gaussNormBound_one
  | succ n ih => simpa [pow_succ] using gaussNormBound_mul₂ ih H

theorem groupRingLifting_of_prime (p : ℕ) [Fact p.Prime] : LiftExists p := by
  intro h k c B hc
  have hB : 0 ≤ B := (norm_nonneg _).trans (hc 0)
  let T := tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)
  let x : Fin h → T := fun m => ⟨X m, tate_X p _ m⟩
  let e : ℂ_[p] → T := fun a => ⟨C a, (gaussNormBound_C (k := k) a).1⟩
  let f : T := ∑ a, e (c a) * ∏ m, (1 + x m) ^ (a m).val
  refine ⟨f, ?_, fun z hz => ?_⟩
  · have ef : (f : MvPowerSeries (Fin h) ℂ_[p]) = ∑ a, C (c a) * ∏ m, (1 + X m) ^ (a m).val := by
      simp [f, e, x]
    rw [ef]
    refine gaussNormBound_sum _ _ hB fun a _ => gaussNormBound_mono (gaussNormBound_mul₂ (gaussNormBound_C (c a))
      (gaussNormBound_prod _ _ (fun _ => 1) fun m _ => gaussNormBound_pow_of_le_one (gaussNormBound_one_add_X m) _)) ?_
    simpa using hc a
  · have hzr : ∀ l, ‖z l‖ ≤ torsionPointRadius p k := fun l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z l) (hz l)
    have hx : ∀ m, tateAlgebraEvalHom p hzr (x m) = z m := fun m => evalCpPowerSeries_X p m z
    have he : ∀ a, tateAlgebraEvalHom p hzr (e a) = a := fun a => by
      show evalCpPowerSeries p z (C a) = a
      rw [← mul_one (C a), ← smul_eq_C_mul, evalCpPowerSeries_smul, evalCpPowerSeries_one, mul_one]
    show tateAlgebraEvalHom p hzr f = _
    simp only [f, map_sum, map_mul, map_prod, map_pow, map_add, map_one, hx, he, groupRingEvalAtRoots]
end
end AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
