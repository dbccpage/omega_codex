import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.LogTermNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key Filter Topology

noncomputable section

theorem exists_norm_eq_levelRadius₂ {Cp : Type} [NontriviallyNormedField Cp] [IsAlgClosed Cp] (p : ℕ)
    [Fact p.Prime] (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ) : ∃ a : Cp, ‖a‖ = levelRadius p n := by
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ (n + 1) := pow_pos hp.pos _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : Cp) hN
  refine ⟨a, ?_⟩
  have h1 : ‖a‖ ^ (p ^ (n + 1)) = (p : ℝ)⁻¹ := by rw [← norm_pow, ha, hpK]
  have h0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNr : (0 : ℝ) < ((p ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hN
  calc ‖a‖ = (‖a‖ ^ (p ^ (n + 1))) ^ ((1 : ℝ) / ((p ^ (n + 1) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_one_div_cancel hNr.ne', Real.rpow_one]
    _ = levelRadius p n := by
        rw [h1, levelRadius, Real.inv_rpow hP.le, neg_div, Real.rpow_neg hP.le]

theorem levelRadius_mem_admissibleNormRadii {Cp : Type} [NontriviallyNormedField Cp] [IsAlgClosed Cp] (p : ℕ)
    [Fact p.Prime] (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ) : levelRadius p n ∈ admissibleNormRadii Cp p :=
  ⟨(levelRadius_bounds Fact.out n).1, (levelRadius_bounds Fact.out n).2, exists_norm_eq_levelRadius₂ p hpK n⟩

theorem levelRadius_pos₄ (p : ℕ) [Fact p.Prime] (n : ℕ) : 0 < levelRadius p n := by
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos hP _

theorem tendsto_levelRadius_one (p : ℕ) [Fact p.Prime] : Tendsto (levelRadius p) atTop (𝓝 1) := by
  have hp : p.Prime := Fact.out
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN : Tendsto (fun n : ℕ => ((p ^ (n + 1) : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt)).comp
      (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => -(1 : ℝ) / ((p ^ (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have := (tendsto_const_nhds (x := (p : ℝ))).rpow he (Or.inl hP.ne')
  rw [Real.rpow_zero] at this
  exact this

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
