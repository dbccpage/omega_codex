import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.BoundedInverse

open MvPolynomial Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem wAbs_teich0 {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (a : L) :
    wAbs v 0 (WittVector.teichmuller p a) =
      ((v a ^ ((p : ℝ) ^ (-(((0 : ℕ) : ℝ) + 2))) : ℝ≥0) : ℝ≥0∞) := by
  have := wAbs_teichmuller_mul_p_pow v 0 0 a
  simpa using this

theorem wAbs_p {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) : wAbs v 0 (p : WittVector p L) = (((p : ℝ≥0))⁻¹ : ℝ≥0) := by
  have := wAbs_teichmuller_mul_p_pow v 0 1 (1 : L)
  simpa using this

theorem wAbs_le_one_of_int {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    (v : Valuation L ℝ≥0) (z : WittVector p L) (hz : ∀ k, v (z.coeff k) ≤ 1) :
    wAbs v 0 z ≤ 1 := by
  unfold wAbs
  refine iSup_le fun k => ?_
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
  calc ((p : ℝ≥0) ^ k)⁻¹ * v (z.coeff k) ^ ((p : ℝ) ^ (-((k : ℝ) + ((0 : ℕ) : ℝ) + 2)))
      ≤ 1 * 1 := mul_le_mul' (inv_pow_le_one' p k)
        (NNReal.rpow_le_one (hz k) (Real.rpow_nonneg (by positivity) _))
    _ = 1 := one_mul 1

theorem teichmuller_mem_AA {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (a : L) : WittVector.teichmuller p a ∈ AA v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  show Tendsto (wittCoeffValuationTerm v (WittVector.teichmuller p a)) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
  simp only [wittCoeffValuationTerm]
  rw [WittVector.teichmuller_coeff_pos p a k (by omega), map_zero,
    NNReal.zero_rpow (Real.rpow_pos_of_pos hp0 _).ne', mul_zero]

theorem natCast_prime_mem_AA {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (v : Valuation L ℝ≥0) : (p : WittVector p L) ∈ AA v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  show Tendsto (wittCoeffValuationTerm v (p : WittVector p L)) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.2 ⟨2, fun k hk => ?_⟩
  simp only [wittCoeffValuationTerm]
  rw [WittVector.coeff_p, if_neg (by omega), map_zero,
    NNReal.zero_rpow (Real.rpow_pos_of_pos hp0 _).ne', mul_zero]

theorem mem_AA_of_coeff_le_one {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (z : WittVector p L) (hz : ∀ k, v (z.coeff k) ≤ 1) : z ∈ AA v := by
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeo : Tendsto (fun k : ℕ => ((p : ℝ≥0)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  show Tendsto (wittCoeffValuationTerm v z) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
    (fun k => by positivity) (fun k => ?_)
  simp only [wittCoeffValuationTerm]
  rw [inv_pow]
  calc ((p : ℝ≥0) ^ k)⁻¹ * v (z.coeff k) ^ ((p : ℝ) ^ (-((k : ℝ) + 2)))
      ≤ ((p : ℝ≥0) ^ k)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (NNReal.rpow_le_one (hz k) (Real.rpow_nonneg (by positivity) _))
          (by positivity)
    _ = ((p : ℝ≥0) ^ k)⁻¹ := mul_one _

theorem decay (p : ℕ) [Fact p.Prime] (s t : ℕ → ℝ≥0) (ε : ℝ≥0) (hε : ε < 1)
    (ht0 : Tendsto t atTop (𝓝 0)) (htε : ∀ a, t a ≤ ε) (hs1 : ∀ m, s m ≤ 1)
    (hrec : ∀ m, s m ≤ ((p : ℝ≥0) ^ m)⁻¹ ∨
      ∃ a b, a + b ≤ m ∧ s m ≤ ((p : ℝ≥0) ^ (m - (a + b)))⁻¹ * (t a * s b)) :
    Tendsto s atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeo : Tendsto (fun k : ℕ => ((p : ℝ≥0)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have key : ∀ δ : ℝ≥0, 0 < δ → ∀ k : ℕ, ∃ M, ∀ m ≥ M, s m ≤ max δ (ε ^ k) := by
    intro δ hδ k
    obtain ⟨A, hA⟩ := eventually_atTop.1 ((tendsto_order.1 ht0).2 δ hδ)
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hgeo).2 δ hδ)
    have hpow : ∀ j, K ≤ j → ((p : ℝ≥0) ^ j)⁻¹ ≤ δ := fun j hj => by
      rw [← inv_pow]; exact (hK j hj).le
    induction k with
    | zero => exact ⟨0, fun m _ => (hs1 m).trans (by simp)⟩
    | succ k ih =>
      obtain ⟨Mk, hMk⟩ := ih
      refine ⟨Mk + A + K, fun m hm => ?_⟩
      rcases hrec m with h | ⟨a, b, hab, h⟩
      · exact h.trans ((hpow m (by omega)).trans (le_max_left _ _))
      · have hfac := inv_pow_le_one' p (m - (a + b))
        by_cases hb : Mk ≤ b
        · calc s m ≤ ((p : ℝ≥0) ^ (m - (a + b)))⁻¹ * (t a * s b) := h
            _ ≤ 1 * (ε * max δ (ε ^ k)) := mul_le_mul' hfac (mul_le_mul' (htε a) (hMk b hb))
            _ ≤ max δ (ε ^ (k + 1)) := by
                rw [one_mul, mul_max_of_nonneg _ _ (by positivity), pow_succ']
                exact max_le_max (mul_le_of_le_one_left (by positivity) hε.le) le_rfl
        · push Not at hb
          by_cases ha : A ≤ a
          · calc s m ≤ ((p : ℝ≥0) ^ (m - (a + b)))⁻¹ * (t a * s b) := h
              _ ≤ 1 * (δ * 1) := mul_le_mul' hfac (mul_le_mul' (hA a ha).le (hs1 b))
              _ ≤ max δ (ε ^ (k + 1)) := by rw [one_mul, mul_one]; exact le_max_left _ _
          · push Not at ha
            calc s m ≤ ((p : ℝ≥0) ^ (m - (a + b)))⁻¹ * (t a * s b) := h
              _ ≤ δ * (1 * 1) := mul_le_mul' (hpow _ (by omega))
                  (mul_le_mul' ((htε a).trans hε.le) (hs1 b))
              _ ≤ max δ (ε ^ (k + 1)) := by rw [one_mul, mul_one]; exact le_max_left _ _
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_of_ge (by positivity)), fun δ hδ => ?_⟩
  have hεk : Tendsto (fun k : ℕ => ε ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hε
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hεk).2 δ hδ)
  obtain ⟨M, hM⟩ := key (δ / 2) (by positivity) k
  exact eventually_atTop.2 ⟨M, fun m hm =>
    lt_of_le_of_lt (hM m hm) (max_lt (NNReal.half_lt_self hδ.ne') (hk k le_rfl))⟩

theorem rec_w {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (e w : WittVector p L) (hw : w = 1 + e * w) (m : ℕ) :
    wittCoeffValuationTerm v w m ≤ ((p : ℝ≥0) ^ m)⁻¹ ∨ ∃ a b, a + b ≤ m ∧
      wittCoeffValuationTerm v w m ≤ ((p : ℝ≥0) ^ (m - (a + b)))⁻¹ * (wittCoeffValuationTerm v e a * wittCoeffValuationTerm v w b) := by
  obtain ⟨i, hi, h1⟩ := shiftedWittValuationTerm_add v 0 m 1 (e * w)
  rw [← hw] at h1
  simp only [wittCoeffValuationTerm_eq_shiftedWittValuationTerm]
  rcases le_total (shiftedWittValuationTerm p v 0 i ((1 : WittVector p L).coeff i)) (shiftedWittValuationTerm p v 0 i ((e * w).coeff i))
    with hle | hle
  · rw [max_eq_right hle] at h1
    obtain ⟨a, b, hab, h3⟩ := mul_coeff_bound v 0 i e w
    right
    refine ⟨a, b, by omega, ?_⟩
    calc _ ≤ _ := h1
      _ ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * (((p : ℝ≥0) ^ (i - (a + b)))⁻¹ *
          (shiftedWittValuationTerm p v 0 a (e.coeff a) * shiftedWittValuationTerm p v 0 b (w.coeff b))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← mul_inv, ← pow_add]
        congr 3; omega
  · rw [max_eq_left hle] at h1
    left
    cases i with
    | zero =>
      calc _ ≤ _ := h1
        _ ≤ ((p : ℝ≥0) ^ (m - 0))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (shiftedWittValuationTerm_one_le p v 0) (by positivity)
        _ = ((p : ℝ≥0) ^ m)⁻¹ := by simp
    | succ i =>
      rw [WittVector.one_coeff_eq_of_pos p L (i + 1) (Nat.succ_pos i), shiftedWittValuationTerm_zero_val,
        mul_zero] at h1
      exact h1.trans (by positivity)

theorem exists_witt_trace_eq_one_wAbs_le (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (C₁ : ℝ≥0) (hC₁ : 1 < C₁) :
    ∃ α : WittVector p L, ∑ g : G, wAct p g α = 1 ∧ wAbs v 0 α ≤ (C₁ : ℝ≥0∞) ∧ α ∈ AA v := by
  classical
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set r : ℝ := (p : ℝ) ^ (-(((0 : ℕ) : ℝ) + 2)) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr2 : r = ((p ^ 2 : ℕ) : ℝ)⁻¹ := by
    rw [hr]; push_cast
    rw [show (-((0 : ℝ) + 2)) = -(2 : ℝ) by ring, Real.rpow_neg hp0.le, Real.rpow_two]
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have root : ∀ a : ℝ≥0, (a ^ (p ^ 2)) ^ r = a := fun a => by
    rw [hr2]; exact NNReal.pow_rpow_inv_natCast a hp2
  set c : ℝ≥0 := max (C₁⁻¹ ^ (p ^ 2)) (((p : ℝ≥0))⁻¹ ^ (p ^ 2)) with hc
  have hc1 : c < 1 := max_lt (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hC₁) hp2)
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) hp2)
  obtain ⟨x, hx, y, hyx, hyinv, hcy, hy1, z, hz, hsum⟩ := t1_witt_thm p G v hv c hc1
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hcy; exact absurd hcy (not_lt.2 (by positivity))
  have hvy : c ^ r < v y ^ r := NNReal.rpow_lt_rpow hcy hrpos
  have hC : C₁⁻¹ < v y ^ r := by
    have h := NNReal.rpow_le_rpow (le_max_left (C₁⁻¹ ^ (p ^ 2)) (((p : ℝ≥0))⁻¹ ^ (p ^ 2))) hrpos.le
    rw [root] at h
    exact lt_of_le_of_lt h hvy
  have hP : ((p : ℝ≥0))⁻¹ < v y ^ r := by
    have h := NNReal.rpow_le_rpow (le_max_right (C₁⁻¹ ^ (p ^ 2)) (((p : ℝ≥0))⁻¹ ^ (p ^ 2))) hrpos.le
    rw [root] at h
    exact lt_of_le_of_lt h hvy
  have hvypos : 0 < v y ^ r := lt_of_le_of_lt (by positivity) hC
  set T := WittVector.teichmuller p (R := L) with hT
  set u := ∑ g : G, wAct p g (T x) with hu
  set e : WittVector p L := -(T y⁻¹ * ((p : WittVector p L) * z)) with he
  have hue : u = T y * (1 - e) := by
    rw [hsum, he]
    have : T y * T y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    linear_combination (-((p : WittVector p L) * z)) * this
  set ε : ℝ≥0 := ((p : ℝ≥0))⁻¹ * (v y ^ r)⁻¹ with hε
  have hε1 : ε < 1 := by
    rw [hε, ← div_eq_mul_inv, div_lt_one hvypos]; exact hP
  have hwe : wAbs v 0 e ≤ (ε : ℝ≥0∞) := by
    have h1 := wAbs_neg_le_wAbs v 0 (T y⁻¹ * ((p : WittVector p L) * z))
    have h2 := wAbs_mul_le_mul v 0 (T y⁻¹) ((p : WittVector p L) * z)
    have h3 := wAbs_mul_le_mul v 0 (p : WittVector p L) z
    have h4 := wAbs_teich0 v y⁻¹
    have h5 := wAbs_p (L := L) v
    have h6 := wAbs_le_one_of_int v z hz
    rw [← he] at h1
    calc wAbs v 0 e ≤ wAbs v 0 (T y⁻¹) * wAbs v 0 ((p : WittVector p L) * z) := h1.trans h2
      _ ≤ wAbs v 0 (T y⁻¹) * (wAbs v 0 (p : WittVector p L) * wAbs v 0 z) := mul_le_mul' le_rfl h3
      _ ≤ (((v y ^ r)⁻¹ : ℝ≥0) : ℝ≥0∞) * ((((p : ℝ≥0))⁻¹ : ℝ≥0) * 1) := by
          rw [h4, h5, map_inv₀, NNReal.inv_rpow]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h6)
      _ = (ε : ℝ≥0∞) := by rw [mul_one, ← ENNReal.coe_mul, hε, mul_comm]
  have heterm : ∀ i, shiftedWittValuationTerm p v 0 i (e.coeff i) ≤ ε := fun i => by
    have := (le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v 0 k (e.coeff k) : ℝ≥0) : ℝ≥0∞)) i).trans hwe
    exact ENNReal.coe_le_coe.1 this
  have he0 : (1 - e).coeff 0 ≠ 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, he, map_neg, map_mul, map_mul,
      WittVector.constantCoeff_apply (x := (p : WittVector p L)), WittVector.coeff_p_zero]
    simp
  obtain ⟨U, hU⟩ := WittVector.isUnit_of_coeff_zero_ne_zero (1 - e) he0
  set w : WittVector p L := ↑U⁻¹ with hwdef
  have hwinv : w * (1 - e) = 1 := by rw [hwdef, ← hU]; exact U.inv_mul
  have hw : w = 1 + e * w := by linear_combination hwinv
  have hwb := inv_bound v e w ε hε1 heterm hw
  have hwA : wAbs v 0 w ≤ 1 := by
    unfold wAbs
    exact iSup_le fun m => by rw [← ENNReal.coe_one]; exact ENNReal.coe_le_coe.2 (hwb m)
  set q : WittVector p L := T y⁻¹ * w with hq
  have hqu : q * u = 1 := by
    rw [hq, hue]
    have : T y⁻¹ * T y = 1 := by rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
    linear_combination (w * (1 - e)) * this + hwinv
  have huinv : ∀ g : G, wAct p g u = u := fun g => wAct_sum_inv p g (T x)
  have hqinv : ∀ g : G, wAct p g q = q := by
    intro g
    have h1 := congrArg (wAct p g) hqu
    rw [map_mul, map_one, huinv g] at h1
    linear_combination q * h1 - (wAct p g q) * hqu
  have heA : e ∈ AA v := by
    rw [he]
    exact neg_mem_boundedWitt v (mul_mem_boundedWitt v (teichmuller_mem_AA v _) (mul_mem_boundedWitt v (natCast_prime_mem_AA v) (mem_AA_of_coeff_le_one v z hz)))
  have hwAA : w ∈ AA v := by
    apply decay p (wittCoeffValuationTerm v w) (wittCoeffValuationTerm v e) ε hε1 heA
      (fun a => by rw [wittCoeffValuationTerm_eq_shiftedWittValuationTerm]; exact heterm a)
      (fun m => by rw [wittCoeffValuationTerm_eq_shiftedWittValuationTerm]; exact hwb m)
      (rec_w v e w hw)
  refine ⟨T x * q, ?_, ?_, mul_mem_boundedWitt v (teichmuller_mem_AA v x) (mul_mem_boundedWitt v (teichmuller_mem_AA v _) hwAA)⟩
  · simp only [map_mul, hqinv]
    rw [← Finset.sum_mul, ← hu, mul_comm]; exact hqu
  · have hxA := wAbs_teich0 v x
    have hyA := wAbs_teich0 v y⁻¹
    calc wAbs v 0 (T x * q) ≤ wAbs v 0 (T x) * wAbs v 0 q := wAbs_mul_le_mul v 0 _ _
      _ ≤ wAbs v 0 (T x) * (wAbs v 0 (T y⁻¹) * wAbs v 0 w) :=
          mul_le_mul' le_rfl (wAbs_mul_le_mul v 0 _ _)
      _ ≤ 1 * ((((v y ^ r)⁻¹ : ℝ≥0) : ℝ≥0∞) * 1) := by
          rw [hxA, hyA, map_inv₀, NNReal.inv_rpow]
          refine mul_le_mul' ?_ (mul_le_mul' le_rfl hwA)
          rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
          exact NNReal.rpow_le_one hx hrpos.le
      _ ≤ (C₁ : ℝ≥0∞) := by
          rw [one_mul, mul_one, ENNReal.coe_le_coe]
          exact inv_le_of_inv_le₀ (by positivity) hC.le

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
