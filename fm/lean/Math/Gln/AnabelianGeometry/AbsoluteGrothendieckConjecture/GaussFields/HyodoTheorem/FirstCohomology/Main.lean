import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.FromOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.OpenSubgroup

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem cocycleSplittingOnSubgroupAt_mono {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
    {S : gaussFieldSetting p CC} {m0 : ℕ} {C C' : ℝ} (hCC : C' ≤ C) (h : cocycleSplittingOnSubgroupAt S m0 C') :
    cocycleSplittingOnSubgroupAt S m0 C := by
  intro ε r κ hK b t ht hbt hbc hb hb0
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hmono : (p : ℝ) ^ C' * t ≤ (p : ℝ) ^ C * t :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 hCC) ht
  obtain ⟨β, x1, hβ, hx1, hrel⟩ := h ε r κ hK b t ht hbt hbc hb hb0
  exact ⟨β, x1, fun j => ⟨(hβ j).1, (hβ j).2.trans hmono⟩, hx1.trans hmono, hrel⟩

theorem cocycleSplittingOnSubgroupUniform_thm : cocycleSplittingOnSubgroupUniform := by
  intro p _ N r0
  refine ⟨max 0 ((Nat.log p N : ℝ) + 1 - Real.logb p r0), le_max_left _ _,
    fun CC _ _ _ _ _ S hN hr => ?_⟩
  have h := cocycleSplittingOnSubgroupAt_log_natDegree S
  rw [hN, hr] at h
  exact cocycleSplittingOnSubgroupAt_mono (le_max_right _ _) h

theorem hyodoCocycleSplittingUniform_thm : HyodoCocycleSplittingUniform.{0} := hyodoSplittingOfSubgroupUniform_thm cocycleSplittingOnSubgroupUniform_thm

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
