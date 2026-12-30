import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.CommutesWithPushforward

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem torsionPoint_mul {h : ℕ} {η ζ : Fin h → ℂ_[p]} (hη : IsPrimePowerTorsionPoint p η) (hζ : IsPrimePowerTorsionPoint p ζ) : IsPrimePowerTorsionPoint p (η * ζ) := by
  obtain ⟨a, ha⟩ := hη
  obtain ⟨b, hb⟩ := hζ
  refine ⟨a + b, fun i => ?_⟩
  have e1 : η i ^ p ^ (a + b) = 1 := by rw [pow_add, pow_mul, ha, one_pow]
  have e2 : ζ i ^ p ^ (a + b) = 1 := by rw [pow_add, mul_comm, pow_mul, hb, one_pow]
  rw [Pi.mul_apply, mul_pow, e1, e2, one_mul]

theorem shift_shift_eq_shift_mul {h : ℕ} {η ζ : Fin h → ℂ_[p]} (hη : IsPrimePowerTorsionPoint p η) (hζ : IsPrimePowerTorsionPoint p ζ) {f : padicComplexPowerSeries p h}
    (hf : ConvergesOnOpenPolydisc₂ p f) : shift p η (shift p ζ f) = shift p (η * ζ) f := by
  have hηζ := torsionPoint_mul hη hζ
  obtain ⟨r1, hr1, -, hz1⟩ := exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  obtain ⟨r2, hr2, h12, hz2⟩ := exists_admissibleRadius_of_torsionPoint hη hr1.2.1
  obtain ⟨r, hr, h2r, hz⟩ := exists_admissibleRadius_of_torsionPoint hηζ hr2.2.1
  have hzζ : ∀ i, ‖ζ i - 1‖ ≤ r := fun i => ((hz1 i).trans h12).trans h2r
  have hzη : ∀ i, ‖η i - 1‖ ≤ r := fun i => (hz2 i).trans h2r
  refine eq_on_convergent_of_gaussNorm_bounded (fun f => shift p η (shift p ζ f)) (fun f => shift p (η * ζ) f)
    (fun f g hf hg => ⟨?_, ?_⟩) (fun f g hf hg => ⟨?_, ?_⟩) (fun a => ?_) (fun j => ?_) hr
    (fun f hf => ⟨?_, ?_⟩) hf
  · rw [torsionShift_add hζ hf hg, torsionShift_add hη (Hd_shift₂ hζ hf) (Hd_shift₂ hζ hg)]
  · exact torsionShift_add hηζ hf hg
  · rw [torsionShift_mul hζ hf hg, torsionShift_mul hη (Hd_shift₂ hζ hf) (Hd_shift₂ hζ hg)]
  · exact torsionShift_mul hηζ hf hg
  · rw [torsionShift_C, torsionShift_C, torsionShift_C]
  · rw [torsionShift_X hζ, torsionShift_add hη (Hd_C _) (Hd_mul₂ (Hd_C _) (Hd_X j)),
      torsionShift_mul hη (Hd_C _) (Hd_X j), torsionShift_C, torsionShift_C, torsionShift_X hη, torsionShift_X hηζ,
      Pi.mul_apply]
    simp only [map_sub, map_mul, map_one]
    ring
  · obtain ⟨m1, g1⟩ := shift_mem_and_gaussNorm_le hζ (rs_pos hr) hzζ (hf r hr)
    obtain ⟨m2, g2⟩ := shift_mem_and_gaussNorm_le hη (rs_pos hr) hzη m1
    exact ⟨m2, g2.trans g1⟩
  · exact shift_mem_and_gaussNorm_le hηζ (rs_pos hr) hz (hf r hr)

theorem evZ_update_one_eq_tsum {h : ℕ} (i : Fin h) (w : ℂ_[p]) (F : padicComplexPowerSeries p h) :
    evZ p (Function.update (1 : Fin h → ℂ_[p]) i w) F =
      ∑' m : ℕ, coeff (Finsupp.single i m) F * (w - 1) ^ m := by
  classical
  unfold evZ AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalCpPowerSeries
  have hinj : Function.Injective (fun m : ℕ => Finsupp.single i m) := Finsupp.single_injective i
  have hsupp : Function.support (fun I : Fin h →₀ ℕ => coeff I F *
      ∏ k, (Function.update (1 : Fin h → ℂ_[p]) i w k - 1) ^ I k) ⊆ Set.range (fun m : ℕ => Finsupp.single i m) := by
    intro I hI
    by_contra hc
    apply hI
    obtain ⟨j, hj, hIj⟩ : ∃ j, j ≠ i ∧ I j ≠ 0 := by
      by_contra hc'
      push Not at hc'
      apply hc
      refine ⟨I i, Finsupp.ext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp
      · rw [Finsupp.single_eq_of_ne hji, hc' j hji]
    simp only
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [Function.update_of_ne hj]
    simp [hIj]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    rw [Function.update_of_ne hb, Finsupp.single_eq_of_ne hb]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end
end AbsoluteGrothendieck.TransportRankOne.Res
