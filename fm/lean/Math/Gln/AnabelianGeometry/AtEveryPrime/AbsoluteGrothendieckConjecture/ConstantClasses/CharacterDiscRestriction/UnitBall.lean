import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.UnitBall
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.Ona
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def levelUnitBallAtEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) : Subring (IteratedPowerSeries D.K) where
  carrier := {f | D.A n D.F f ∧ D.gn n f ≤ 1}
  mul_mem' := fun ha hb => ⟨D.lp_A_mul le_rfl ha.1 hb.1,
    (D.componentNorm_mul_le (D.levelRing_mono_subfield n le_top ha.1) (D.levelRing_mono_subfield n le_top hb.1)).trans
      (mul_le_one₀ ha.2 (D.componentNorm_nonneg n _) hb.2)⟩
  one_mem' := ⟨D.lp_A_one, (D.componentNorm_one n).le⟩
  add_mem' := fun ha hb => ⟨D.lp_A_add le_rfl ha.1 hb.1,
    (D.componentNorm_add_le_max (D.levelRing_mono_subfield n le_top ha.1) (D.levelRing_mono_subfield n le_top hb.1)).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨D.lp_A_zero, ((D.componentNorm_eq_zero_iff D.lp_A_zero).2 rfl).le.trans zero_le_one⟩
  neg_mem' := fun ha => ⟨D.lp_A_neg ha.1, (D.componentNorm_neg n _).le.trans ha.2⟩

theorem mem_levelUnitBall_iff_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {f : IteratedPowerSeries D.K} : f ∈ levelUnitBallAtEveryPrime D n ↔ D.A n D.F f ∧ D.gn n f ≤ 1 := Iff.rfl

theorem levelRing_top_of_mem_levelUnitBall_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {f : IteratedPowerSeries D.K} (hf : f ∈ levelUnitBallAtEveryPrime D n) : D.A n ⊤ f := D.levelRing_mono_subfield n le_top hf.1

theorem groupLike_sub_one_mem_levelUnitBall_atEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (a : Fin h → ℤ_[p]) : D.br a - 1 ∈ levelUnitBallAtEveryPrime D n := by
  refine sub_mem ((mem_levelUnitBall_iff_atEveryPrime D).2 ⟨D.bracket_mem_levelRing n _ a, ?_⟩) (one_mem _)
  have := D.componentNorm_bracket_mul (n := n) a D.lp_A_one
  rw [mul_one, D.componentNorm_one] at this
  exact this.le

theorem gn_kC_mul_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} (c : D.K) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) :
    D.gn n (kC c * f) = ‖c‖ * D.gn n f := by
  have h1 := twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) c
  rw [(D.componentNorm_eq_and_mul h1.1 hf).2]; congr 1; exact h1.2

theorem exists_levelNorm_groupLike_sub_one_pow_lt_one_atEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (a : Fin h → ℤ_[p]) : ∃ N, 0 < N ∧ D.gn n ((D.br a - 1) ^ N) < 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).mul_const ‖D.β a‖ |>.const_mul (D.r n)
  rw [zero_mul, mul_zero] at ht
  obtain ⟨l, hl⟩ := (ht.eventually_lt_const (PB.zero_lt_expConvergenceRadius₂ (p := p))).exists
  have hT : D.InLevelSublattice n (p ^ l • a) := by
    unfold PBAtEveryPrime.InLevelSublattice
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], (D.β_smul _ a).1, map_natCast, map_natCast, Nat.cast_pow, norm_mul,
      norm_pow, D.norm_p]
    exact hl
  refine ⟨p ^ l, pow_pos hp.pos l, ?_⟩
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq hp (⟨_, groupLike_sub_one_mem_levelUnitBall_atEveryPrime D n a⟩ : levelUnitBallAtEveryPrime D n) 1 l
  have hw' := congrArg (levelUnitBallAtEveryPrime D n).subtype hw
  simp only [map_add, map_pow, map_mul, map_one, map_natCast, Subring.coe_subtype, sub_add_cancel, one_pow,
    mul_one, D.groupLike_pow_eq_groupLike_nsmul] at hw'
  have e : (D.br a - 1) ^ p ^ l = (D.br (p ^ l • a) - 1) + -(kC (p : D.K) * ((D.br a - 1) * w)) := by
    rw [hw', map_natCast]; ring
  have hm : (D.br a - 1) * w ∈ levelUnitBallAtEveryPrime D n := mul_mem (groupLike_sub_one_mem_levelUnitBall_atEveryPrime D n a) w.2
  have hk : D.A n ⊤ (kC (p : D.K) * ((D.br a - 1) * w)) := by
    rw [map_natCast]; exact levelRing_top_of_mem_levelUnitBall_atEveryPrime D (mul_mem (natCast_mem _ p) hm)
  rw [e]
  refine (D.componentNorm_add_le_max (levelRing_top_of_mem_levelUnitBall_atEveryPrime D (groupLike_sub_one_mem_levelUnitBall_atEveryPrime D n _)) (D.lp_A_neg hk)).trans_lt (max_lt ?_ ?_)
  · have h1 := D.br_OP_and_ga_eq_one n hT
    rw [D.componentNorm_eq_gaussNorm_of_twoVarTate (D.lp_P_sub (D.lp_P_top h1.1.1) D.lp_P_one).1]; exact h1.2.2
  · rw [D.componentNorm_neg, gn_kC_mul_atEveryPrime D _ (levelRing_top_of_mem_levelUnitBall_atEveryPrime D hm), D.norm_p]
    exact (mul_le_of_le_one_right (by positivity) hm.2).trans_lt hp1

theorem gn_pow_le_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {x : IteratedPowerSeries D.K} (hx : D.A n ⊤ x) (k : ℕ) : D.gn n (x ^ k) ≤ D.gn n x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, D.componentNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (D.componentNorm_mul_le (D.lp_A_pow le_top hx k) hx).trans (mul_le_mul_of_nonneg_right ih (D.componentNorm_nonneg n x))

end

end AbsoluteGrothendieck.ConstantClassPlane.Ona
