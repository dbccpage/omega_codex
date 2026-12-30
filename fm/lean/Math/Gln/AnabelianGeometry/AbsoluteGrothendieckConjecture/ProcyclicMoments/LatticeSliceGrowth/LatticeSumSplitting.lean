import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.Chart

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_appr_le (z : ℤ_[p]) (n : ℕ) : ‖z - ((z.appr n : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (PadicInt.appr_spec n z)

theorem nat_unique {z : ℤ_[p]} {n a b : ℕ} (ha : a < p ^ n) (hb : b < p ^ n)
    (h1 : ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) (h2 : ‖z - (b : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    a = b := by
  have e1 := (AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_sub_le_iff (p := p) z (a : ℤ_[p]) n).1 h1
  have e2 := (AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_sub_le_iff (p := p) z (b : ℤ_[p]) n).1 h2
  rw [e1, map_natCast, map_natCast] at e2
  have := congrArg ZMod.val e2
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem lattice_sum_splitting : Split_Cut p := by
  intro ι _ μ s s'' k C₀ x B hB hb f hf
  classical
  choose g hg using fun j : ℕ => SLc_ind s s'' k C₀ 0 ((j : ℕ) : ℤ_[p]) x
  have hfe : f = ∑ j ∈ Finset.range (p ^ C₀), (1 : ℂ_[p]) • g j := by
    ext y
    rw [gc_sum_apply]
    by_cases hy : y ∈ FormCongruentOneSet p s k ∩ cell p 1 x
    · rw [(hf y).1 hy]
      rw [Finset.sum_eq_single ((s'' y).appr C₀)]
      · rw [one_mul]
        refine ((hg _ y).1 ⟨⟨?_, ?_⟩, hy.2⟩).symm
        · simpa [FormCongruentOneSet] using hy.1
        · simpa using norm_sub_appr_le (s'' y) C₀
      · intro j hj hne
        rw [(hg j y).2 ?_, mul_zero]
        rintro ⟨⟨_, h2⟩, _⟩
        refine hne (nat_unique (Finset.mem_range.1 hj) (PadicInt.appr_lt _ _) ?_ (norm_sub_appr_le _ _))
        simpa using h2
      · intro h
        exact absurd (Finset.mem_range.2 (PadicInt.appr_lt _ _)) h
    · rw [(hf y).2 hy]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [(hg j y).2 ?_, mul_zero]
      rintro ⟨⟨h1, _⟩, h3⟩
      exact hy ⟨by simpa [FormCongruentOneSet] using h1, h3⟩
  rw [hfe, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun j _ => ?_
  rw [map_smul, smul_eq_mul, one_mul]
  exact hb _ _ (hg j)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
