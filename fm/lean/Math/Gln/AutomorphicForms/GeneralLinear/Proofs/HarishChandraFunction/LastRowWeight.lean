import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.HaarMeasureComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.InversionInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration Metric

lemma lint_pi {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (φ : X → ℝ≥0∞) (hφ : Measurable φ) : ∀ n : ℕ,
    ∫⁻ t : Fin n → X, ∏ j, φ (t j) ∂(Measure.pi fun _ => μ) = (∫⁻ x, φ x ∂μ) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have : ∀ z : X × (Fin n → X), ∏ j, φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm z j) =
        φ z.1 * ∏ j, φ (z.2 j) := by
      intro z
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove]
    simp only [this]
    have mg : Measurable fun t : Fin n → X => ∏ j, φ (t j) := by fun_prop
    rw [lintegral_prod_mul (f := φ) (g := fun t : Fin n → X => ∏ j, φ (t j)) hφ.aemeasurable mg.aemeasurable]
    have ih' : ∫⁻ t : Fin n → X, ∏ j, φ (t j) ∂(Measure.pi fun j : Fin n => (fun _ : Fin (n + 1) => μ) (Fin.succAbove 0 j)) = (∫⁻ x, φ x ∂μ) ^ n := ih
    rw [ih', pow_succ, mul_comm]

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem ball_meas (L : LF μ d Kp) (c x : K) (hx : x ≠ 0) (ε : ℝ) :
    μ (closedBall c (‖x‖ * ε)) = ENNReal.ofReal (‖x‖ ^ d) * μ (closedBall 0 ε) := by
  have := L.haar
  have h := congrArg (fun m : Measure K => m (closedBall 0 ε)) (L.scal x⁻¹ (inv_ne_zero hx))
  simp only [Measure.smul_apply, smul_eq_mul, norm_inv, inv_pow, inv_inv] at h
  rw [Measure.map_apply (measurable_const_mul _) measurableSet_closedBall] at h
  rw [Measure.addHaar_closedBall_center, ← h]
  congr 1
  ext t
  have := norm_pos_iff.2 hx
  simp only [mem_closedBall_zero_iff, Set.mem_preimage, norm_mul, norm_inv]
  rw [inv_mul_le_iff₀ this]

theorem rad (L : LF μ d Kp) (R a : ℝ) (hR : 0 < R) (ha0 : 0 ≤ a) (ha : a < d) :
    ∫⁻ t in closedBall (0 : K) R, ENNReal.ofReal ‖t‖ ^ (-a) ∂μ < ⊤ := by
  have := L.haar
  obtain ⟨b, hb⟩ := L.nt
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  set r := ‖b‖⁻¹ with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ hb
  let S : ℕ → Set K := fun j => closedBall 0 (r ^ j * R) \ closedBall 0 (r ^ (j + 1) * R)
  have hc : closedBall (0 : K) R ⊆ {0} ∪ ⋃ j, S j := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inl h0
    right
    have hex : ∃ j : ℕ, r ^ (j + 1) * R < ‖t‖ := by
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 h0) hR) r1
      refine ⟨j, lt_of_le_of_lt ?_ ((lt_div_iff₀ hR).1 hj)⟩
      gcongr ?_ * R
      exact pow_le_pow_of_le_one r0.le r1.le j.le_succ
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, by simpa using Nat.find_spec hex⟩
    rw [mem_closedBall_zero_iff] at ht ⊢
    rcases h : Nat.find hex with _ | j
    · simpa using ht
    · exact not_lt.1 (Nat.find_min hex (by omega))
  have hS : ∀ j, ∫⁻ t in S j, ENNReal.ofReal ‖t‖ ^ (-a) ∂μ ≤
      ENNReal.ofReal ((r * R) ^ (-a) * (r ^ ((d : ℝ) - a)) ^ j) * μ (closedBall 0 R) := by
    intro j
    have hp : 0 < r ^ (j + 1) * R := by positivity
    calc _ ≤ ∫⁻ _ in S j, ENNReal.ofReal ((r ^ (j + 1) * R) ^ (-a)) ∂μ := by
          refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall) fun t ht => ?_
          have h1 : r ^ (j + 1) * R < ‖t‖ := by simpa using ht.2
          rw [ENNReal.ofReal_rpow_of_pos (hp.trans h1)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hp h1.le (by linarith))
      _ ≤ ENNReal.ofReal ((r ^ (j + 1) * R) ^ (-a)) * μ (closedBall 0 (‖b⁻¹ ^ j‖ * R)) := by
          rw [setLIntegral_const, norm_pow, norm_inv]
          gcongr
          exact Set.diff_subset
      _ = _ := by
          rw [ball_meas L 0 _ (pow_ne_zero _ (inv_ne_zero hb0)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), norm_pow, norm_inv, ← hr]
          congr 2
          rw [pow_succ, mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r j, ← Real.rpow_mul r0.le,
            ← Real.rpow_natCast (r ^ (j : ℝ)), ← Real.rpow_mul r0.le, ← Real.rpow_natCast (r ^ _) j, ← Real.rpow_mul r0.le,
            mul_comm _ ((r * R) ^ (-a)), mul_assoc, ← Real.rpow_add r0]
          congr 2
          ring
  refine lt_of_le_of_lt (lintegral_mono_set hc) (lt_of_le_of_lt (lintegral_union_le _ _ _) ?_)
  rw [setLIntegral_measure_zero _ _ L.null, zero_add]
  refine lt_of_le_of_lt ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hS)) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (isCompact_closedBall _ _).measure_lt_top
  refine Summable.tsum_ofReal_lt_top (Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_))
  exact Real.rpow_lt_one r0.le r1 (by linarith)

def lr (a : ℝ) (x : Mx (n + 1) K) : ℝ≥0∞ := ∏ j, ENNReal.ofReal ‖x (Fin.last n) j‖ ^ (-a)

theorem lr_meas (a : ℝ) : Measurable (lr a : Mx (n + 1) K → ℝ≥0∞) := by
  unfold lr; fun_prop

theorem box (L : LF μ d Kp) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < d) (C : Set (Mx (n + 1) K)) (hC : IsCompact C) :
    ∫⁻ x in C, lr a x ∂muM μ (n + 1) (n + 1) < ⊤ := by
  have := L.haar
  obtain ⟨R, hR, hC'⟩ := hC.isBounded.subset_closedBall_lt 0 0
  let φ : K → ℝ≥0∞ := (closedBall 0 R).indicator fun t => 1 + ENNReal.ofReal ‖t‖ ^ (-a)
  have hφ : Measurable φ := Measurable.indicator (by fun_prop) measurableSet_closedBall
  have h1 : ∫⁻ t, φ t ∂μ < ⊤ := by
    rw [lintegral_indicator measurableSet_closedBall, lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    exact ENNReal.add_lt_top.2 ⟨(isCompact_closedBall _ _).measure_lt_top, rad L R a hR ha0 ha⟩
  have h2 := lint_pi (Measure.pi fun _ : Fin (n + 1) => μ) (fun t => ∏ j, φ (t j)) (by fun_prop) (n + 1)
  rw [lint_pi μ φ hφ] at h2
  calc _ ≤ ∫⁻ x in C, ∏ i, ∏ j, φ (x i j) ∂muM μ (n + 1) (n + 1) := by
        refine setLIntegral_mono' hC.measurableSet fun x hx => ?_
        have hx' : ∀ i j, φ (x i j) = 1 + ENNReal.ofReal ‖x i j‖ ^ (-a) := fun i j => by
          refine Set.indicator_of_mem (mem_closedBall_zero_iff.2 ?_) _
          exact ((norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)).trans (mem_closedBall_zero_iff.1 (hC' hx))
        simp only [hx']
        rw [Fin.prod_univ_castSucc]
        refine le_trans (Finset.prod_le_prod' fun j _ => le_add_self) (le_mul_of_one_le_left' ?_)
        exact Finset.one_le_prod' fun i _ => Finset.one_le_prod' fun j _ => le_self_add
    _ ≤ ∫⁻ x, ∏ i, ∏ j, φ (x i j) ∂muM μ (n + 1) (n + 1) := setLIntegral_le_lintegral _ _
    _ < ⊤ := by
        unfold muM
        rw [h2]
        exact ENNReal.pow_lt_top (ENNReal.pow_lt_top h1)

theorem avg {J : Subgroup (GL (Fin n) K)} {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn J ν) (m : Measure (GL (Fin n) K)) [SFinite m] [m.IsMulRightInvariant]
    (S : Set (GL (Fin n) K)) (hS : MeasurableSet S) (hJ : ∀ x, ∀ κ ∈ J, x * κ ∈ S ↔ x ∈ S) (F : GL (Fin n) K → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in S, F x ∂m = ∫⁻ x in S, ∫⁻ κ, F (x * κ) ∂ν ∂m := by
  have := hν.prob
  have h3 : Measurable (Function.uncurry fun (x κ : GL (Fin n) K) => F (x * κ)) := hF.comp measurable_mul
  rw [lintegral_lintegral_swap h3.aemeasurable]
  have h1 : ∀ᵐ κ ∂ν, ∫⁻ x in S, F (x * κ) ∂m = ∫⁻ x in S, F x ∂m := hν.ae.mono fun κ hκ => by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS, ← lintegral_mul_right_eq_self (S.indicator F) κ]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hJ x κ hκ).2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hJ x κ hκ).1 h)]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

theorem mul_mem_set_mul_subgroup_iff (J : Subgroup (GL (Fin n) K)) (Ω : Set (GL (Fin n) K)) (x : GL (Fin n) K) : ∀ κ ∈ J, x * κ ∈ Ω * (J : Set _) ↔ x ∈ Ω * (J : Set _) := by
  intro κ hκ
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b * κ⁻¹, J.mul_mem hb (J.inv_mem hκ), by simp only [] at h ⊢; rw [← mul_assoc, h, mul_inv_cancel_right]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b * κ, J.mul_mem hb hκ, (mul_assoc _ _ _).symm⟩

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
