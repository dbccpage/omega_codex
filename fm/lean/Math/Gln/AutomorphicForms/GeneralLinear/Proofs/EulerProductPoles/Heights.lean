import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.HeightBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.PowerSumsDetermineMultiset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem main : NumberFieldPlaces.St_q1 → ClosedFamilyHeightsConstant := by
  intro hq1 Θ F _ _ S C hapi c
  have hq : ∀ v : Pl F, 1 < q v := fun v => by linarith [(hq1 F).1 v]
  have hnz : ∀ d, ∀ v ∉ S, ∀ z ∈ C.sys d v, z ≠ 0 := fun d v hv => (hapi.nrm S _ (C.cusp d) v hv).2
  have hmir : ∀ d, ∀ v ∉ S, C.sys d v = (C.sys d v).map (fun z => (conj z)⁻¹) := by
    intro d v hv
    have := congrArg (Multiset.map (·⁻¹)) (hapi.uni S _ (C.cusp d) v hv).1
    rw [Multiset.map_map, Multiset.map_map] at this
    simpa only [Function.comp_def, inv_inv, Multiset.map_id'] using this
  have hkey : ∀ d, ∀ v ∉ S, ∀ w ∈ C.sys d v, 2 * Real.log ‖w‖ < Real.log (q v) := by
    intro d v hv w hw
    have h1 := (hapi.uni S _ (C.cusp d) v hv).2 w hw
    have h2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 (hnz d v hv w hw)) 2
    have := Real.log_lt_log h2 h1
    rwa [Real.log_pow] at this
  have habs : ∀ d, ∀ v ∉ S, ∀ z ∈ C.sys d v, |hgt v z| < 1 / 2 := by
    intro d v hv z hz
    have hL : 0 < Real.log (q v) := Real.log_pos (hq v)
    have up := hkey d v hv z hz
    rw [hmir d v hv] at hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have lo := hkey d v hv w hw
    have e : Real.log ‖(conj w)⁻¹‖ = -Real.log ‖w‖ := by
      rw [norm_inv, Complex.norm_conj, Real.log_inv]
    unfold hgt
    rw [e] at up ⊢
    rw [abs_lt, lt_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> linarith
  choose P hP using fun d => C.prods d c
  have hpow : ∀ Y : ℝ, 0 < Y → ∀ k : ℕ, ∃ mk : Multiset (ℝ × C.B), ∀ v ∉ S,
      NN Y v (C.sys c v) ^ k = (mk.map fun x => Y ^ x.1 * NN Y v (C.sys x.2 v)).sum := by
    intro Y hY k
    induction k with
    | zero =>
      refine ⟨{(0, C.o)}, fun v hv => ?_⟩
      simp only [pow_zero, Multiset.map_singleton, Multiset.sum_singleton, Real.rpow_zero, one_mul]
      rw [C.o_eq v hv]
      exact (NN_one Y v).symm
    | succ k ih =>
      obtain ⟨mk, hmk⟩ := ih
      refine ⟨mk.bind fun x => (P x.2).map fun x' => (x.1 + x'.1, x'.2), fun v hv => ?_⟩
      rw [pow_succ, hmk v hv, ← Multiset.sum_map_mul_right, Multiset.map_bind, Multiset.sum_bind]
      congr 1
      apply Multiset.map_congr rfl
      intro x _
      have hmm : ∀ y ∈ (P x.2).map (fun x' => (x'.1, C.sys x'.2)), ∀ w ∈ y.2 v, w ≠ 0 := by
        intro y hy w hw
        obtain ⟨x', -, rfl⟩ := Multiset.mem_map.1 hy
        exact hnz x'.2 v hv w hw
      rw [mul_assoc, ← NN_tensor_eq_mul Y hY v _ _ (hnz x.2 v hv) (hnz c v hv),
        NN_terms Y hY v (hq v) _ _ _ (hP x.2 v hv) hmm]
      simp only [Multiset.map_map, Function.comp_def]
      rw [← Multiset.sum_map_mul_left]
      congr 1
      apply Multiset.map_congr rfl
      intro x' _
      rw [Real.rpow_add hY]
      ring
  have hle : ∀ Y : ℝ, 1 < Y → ∀ v ∉ S, ∀ v' ∉ S, NN Y v (C.sys c v) ≤ NN Y v' (C.sys c v') := by
    intro Y hY v hv v' hv'
    have hY0 : 0 < Y := by linarith
    have hd : ∀ d, NN Y v (C.sys d v) ≤ Y * NN Y v' (C.sys d v') ∧ 0 < NN Y v' (C.sys d v') := by
      intro d
      obtain ⟨n, hn0, hn⟩ := hapi.card S _ (C.cusp d)
      have b1 := (NN_bounds Y hY.le v _ (habs d v hv)).2
      have b2 := (NN_bounds Y hY.le v' _ (habs d v' hv')).1
      rw [hn v hv] at b1
      rw [hn v' hv'] at b2
      have e : Y ^ (1 / 2 : ℝ) = Y * Y ^ (-(1 / 2) : ℝ) := by
        rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add hY0, Real.rpow_one]
        norm_num
      have hp : 0 < (n : ℝ) * Y ^ (-(1 / 2) : ℝ) :=
        mul_pos (by exact_mod_cast hn0) (Real.rpow_pos_of_pos hY0 _)
      constructor
      · rw [e] at b1
        nlinarith
      · linarith
    apply le_of_pow_le _ _ Y (hd c).2
    intro k
    obtain ⟨mk, hmk⟩ := hpow Y hY0 k
    rw [hmk v hv, hmk v' hv', ← Multiset.sum_map_mul_left]
    apply Multiset.sum_map_le_sum_map
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd x.2).1 (Real.rpow_nonneg hY0.le _)
  have : Infinite (Pl F) := (hq1 F).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  refine ⟨(C.sys c v₀).map (hgt v₀), fun v hvS => ?_⟩
  show (C.sys c v).map (hgt v) = (C.sys c v₀).map (hgt v₀)
  have hinj : Function.Injective fun t : ℝ => (2 : ℝ) ^ t := by
    intro s t hst
    have := congrArg (Real.logb 2) hst
    simpa [Real.logb_rpow] using this
  apply Multiset.map_injective hinj
  apply GeneralLinearForms.Proofs₂.L_b15.multiset_eq_of_pow_sum
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨n, -, hn⟩ := hapi.card S _ (C.cusp c)
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, Multiset.card_map, nsmul_eq_mul, mul_one]
    rw [hn v hvS, hn v₀ hv₀]
  · have hY : 1 < (2 : ℝ) ^ i := one_lt_pow₀ (by norm_num) hi.ne'
    have e : ∀ w : Pl F, ((((C.sys c w).map (hgt w)).map fun t => (2 : ℝ) ^ t).map (· ^ i)).sum =
        NN ((2 : ℝ) ^ i) w (C.sys c w) := by
      intro w
      unfold NN
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (hgt w z),
        Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [e, e]
    exact le_antisymm (hle _ hY v hvS v₀ hv₀) (hle _ hY v₀ hv₀ v hvS)

end GeneralLinearForms.Proofs₂.HeightBounds
