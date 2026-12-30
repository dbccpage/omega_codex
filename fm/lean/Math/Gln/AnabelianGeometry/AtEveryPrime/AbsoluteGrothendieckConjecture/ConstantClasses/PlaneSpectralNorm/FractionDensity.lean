import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.FractionDensity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormUpperBound

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho Filter Topology

noncomputable section

theorem poly_app_atEveryPrime {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h) {n : ℕ} (R : Subring (IteratedPowerSeries D.K))
    (K1 : Subfield D.K) (hK : (D.F : Set D.K) ⊆ closure (K1 : Set D.K)) (hC : ∀ c ∈ K1, kC c ∈ R)
    (hX : (PowerSeries.X : IteratedPowerSeries D.K) ∈ R) (hy : planeY D.K ∈ R) {g : IteratedPowerSeries D.K} (hg : D.IsConvergentOverSubfield n g) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ R, T2 (D.r n) (D.ρ n) u ∧ D.ga n (g - u) ≤ ε := by
  classical
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  have hfin : {q : ℕ × ℕ | ¬ ‖co g q.1 q.2‖ * D.r n ^ q.1 * D.ρ n ^ q.2 < ε}.Finite :=
    Filter.eventually_cofinite.1 (hg.1.eventually (gt_mem_nhds hε))
  have hc : ∀ q : ℕ × ℕ, ∃ c ∈ K1, ‖co g q.1 q.2 - c‖ * D.r n ^ q.1 * D.ρ n ^ q.2 ≤ ε := by
    intro q
    have hw : 0 < D.r n ^ q.1 * D.ρ n ^ q.2 := by positivity
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 (hK (hg.2 q.1 q.2)) _ (div_pos hε hw)
    rw [dist_eq_norm, lt_div_iff₀ hw, ← mul_assoc] at hd
    exact ⟨c, hc, hd.le⟩
  choose c hc1 hc2 using hc
  obtain ⟨TR, hTR⟩ := T2_ring (K := D.K) hr hρ
  refine ⟨∑ q ∈ hfin.toFinset, kC (c q) * PowerSeries.X ^ q.1 * planeY D.K ^ q.2,
    sum_mem fun q _ => mul_mem (mul_mem (hC _ (hc1 q)) (pow_mem hX _)) (pow_mem hy _),
    (hTR _).1 (sum_mem fun q _ => mul_mem (mul_mem ((hTR _).2 (twoVarTate_planeConst_and_gaussNorm hr hρ _).1)
      (pow_mem ((hTR _).2 (T2_X hr hρ).1) _)) ((hTR _).2 (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime D n _).1)), ?_⟩
  refine Real.iSup_le (fun q => ?_) hε.le
  have e : co (g - ∑ q ∈ hfin.toFinset, kC (c q) * PowerSeries.X ^ q.1 * planeY D.K ^ q.2) q.1 q.2 =
      co g q.1 q.2 - if q ∈ hfin.toFinset then c q else 0 := by
    rw [co, map_sub, map_sub, map_sum, map_sum, ← Finset.sum_ite_eq]
    congr 1
    exact Finset.sum_congr rfl fun q' _ => co_mon (c q') q' q.1 q.2
  rw [e]
  split_ifs with hq
  · exact hc2 q
  · rw [sub_zero]
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hq
    exact hq.le
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem X_mem_and_const_mem_fractionSubring_atEveryPrime (R : Subring (IteratedPowerSeries s.G.CC)) (hy : planeY _ ∈ R)
    (hR : ∀ f ∈ s.S.PolydiscTateAlgebra (baseGaussFieldAtEveryPrime s), levelLeafSeriesToPlaneAtEveryPrime s n f ∈ R) : (PowerSeries.X : IteratedPowerSeries s.G.CC) ∈ planeFractionSubring R ∧
    ∀ c ∈ Subfield.closure ((s.G.C' : Set s.G.CC) ∪ Set.range s.G.θ), kC c ∈ planeFractionSubring R := by
  have hC : ∀ c ∈ baseGaussFieldAtEveryPrime s, kC c ∈ R := fun c hc => by
    rw [← leafSeriesToPlane_C_eq_const s.S (levelSubstScalarAtEveryPrime s n)]
    exact hR _ (mon_OP s.S _ 0 hc)
  have hX : ∀ i, kC (levelSubstScalarAtEveryPrime s n i) * (if i = 0 then PowerSeries.X else planeY s.G.CC) ∈ R := fun i => by
    rw [← leafSeriesToPlane_X s.S (levelSubstScalarAtEveryPrime s n)]
    exact hR _ (mon_OP s.S _ _ (one_mem _))
  have hp : (p : s.G.CC) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hpF : (p : s.G.CC) ^ n ∈ baseGaussFieldAtEveryPrime s := pow_mem (natCast_mem_baseGaussField_atEveryPrime s p) n
  have ht : firstGaussVariable₂AtEveryPrime s ≠ 0 := norm_ne_zero_iff.1 (by rw [firstGaussVariable₂AtEveryPrime, norm_gaussVariable_eq_one₃_atEveryPrime]; exact one_ne_zero)
  refine ⟨⟨kC ((p : s.G.CC) ^ n * firstGaussVariable₂AtEveryPrime s), hC _ (mul_mem hpF (gaussVariable_mem_baseGaussField_atEveryPrime s 0)), kC_ne_zero (mul_ne_zero hp ht), ?_⟩,
    fun c hc => mem_FrK.1 ((Subfield.closure_le (t := constantFractionSubfield R)).2 ?_ hc)⟩
  · simpa [levelSubstScalarAtEveryPrime] using hX 0
  · rintro a (ha | ⟨i, rfl⟩)
    · exact le_Fr (hC a (mem_baseGaussField_of_mem_constants_atEveryPrime s ha))
    · refine Fin.addCases (fun j => le_Fr (hC _ (gaussVariable_mem_baseGaussField_atEveryPrime s j))) (fun l => ?_) i
      have hy0 : planeY s.G.CC ≠ 0 := fun h => PowerSeries.X_ne_zero
        (PowerSeries.C_injective (h.trans (map_zero _).symm))
      refine ⟨kC ((p : s.G.CC) ^ n * s.S.vr' (Fin.cast s.O.he.symm l)) * planeY _,
        mul_mem (hC _ (mul_mem hpF (vr_mem_baseGaussField_atEveryPrime s _))) hy,
        mul_ne_zero (kC_ne_zero (mul_ne_zero hp (s.S.vr'_ne _))) hy0, ?_⟩
      have := hX (Fin.cast s.O.he.symm l).succ
      rw [if_neg (Fin.succ_ne_zero _), levelSubstScalarAtEveryPrime, Fin.cons_succ, map_mul, mul_right_comm] at this
      exact this

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
