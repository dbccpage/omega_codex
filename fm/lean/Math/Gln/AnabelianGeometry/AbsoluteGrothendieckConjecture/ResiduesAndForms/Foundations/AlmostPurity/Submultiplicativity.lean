import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Multiplicativity

open MvPolynomial Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem mul_coeff_bound {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (v : Valuation L ℝ≥0) (n m : ℕ) (x y : WittVector p L) :
    ∃ i j, i + j ≤ m ∧ shiftedWittValuationTerm p v n m ((x * y).coeff m) ≤
      ((p : ℝ≥0) ^ (m - (i + j)))⁻¹ * (shiftedWittValuationTerm p v n i (x.coeff i) * shiftedWittValuationTerm p v n j (y.coeff j)) := by
  classical
  have hX := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x m
  have hY := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff y m
  set a : ℕ → L := fun i => ((frobeniusEquiv L p).symm ^ i) (x.coeff i) with ha
  set b : ℕ → L := fun j => ((frobeniusEquiv L p).symm ^ j) (y.coeff j) with hb
  set T : L → ℕ → WittVector p L :=
    fun c l => WittVector.teichmuller p c * (p : WittVector p L) ^ l with hT
  set X := ∑ i ∈ Finset.Iic m, T (a i) i with hXdef
  set Y := ∑ j ∈ Finset.Iic m, T (b j) j with hYdef
  set S := Finset.Iic m ×ˢ Finset.Iic m with hS
  set f : ℕ × ℕ → WittVector p L := fun q => T (a q.1 * b q.2) (q.1 + q.2) with hf
  set F := S.filter (fun q : ℕ × ℕ => q.1 + q.2 ≤ m) with hFdef
  set Z := ∑ q ∈ F, f q with hZ
  have hXY : X * Y = ∑ q ∈ S, f q := by
    rw [hXdef, hYdef, Finset.sum_mul_sum, hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hT, hf, map_mul, pow_add]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q : ℕ × ℕ => q.1 + q.2 ≤ m) f
  have hrest : (p : WittVector p L) ^ (m + 1) ∣
      ∑ q ∈ S.filter (fun q : ℕ × ℕ => ¬ q.1 + q.2 ≤ m), f q := by
    refine Finset.dvd_sum fun q hq => ?_
    have hq2 := (Finset.mem_filter.1 hq).2
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have hdiff : (p : WittVector p L) ^ (m + 1) ∣ x * y - Z := by
    have e : x * y - Z = (x - X) * y + X * (y - Y) + (X * Y - Z) := by ring
    rw [e]
    refine dvd_add (dvd_add (Dvd.dvd.mul_right hX _) (Dvd.dvd.mul_left hY _)) ?_
    rw [hXY, ← hsplit, hZ, hFdef, add_sub_cancel_left]
    exact hrest
  have hcoeff := coeff_eq_of_dvd hdiff
  have hFne : F.Nonempty := ⟨(0, 0), by simp [hFdef, hS]⟩
  obtain ⟨q, hq, k, hk, hbd⟩ := shiftedWittValuationTerm_sum_bound v n F hFne f m
  have hqm := (Finset.mem_filter.1 hq).2
  rw [hcoeff]
  by_cases hkq : k = q.1 + q.2
  · refine ⟨q.1, q.2, hqm, ?_⟩
    subst hkq
    have hval : shiftedWittValuationTerm p v n (q.1 + q.2) ((f q).coeff (q.1 + q.2)) =
        ((p : ℝ≥0) ^ (q.1 + q.2))⁻¹ * v (a q.1 * b q.2) ^ ((p : ℝ) ^ (-((n : ℝ) + 2))) :=
      shiftedWittValuationTerm_teich_same v n (q.1 + q.2) (a q.1 * b q.2)
    rw [hval] at hbd
    rw [shiftedWittValuationTerm_root v n q.1 (x.coeff q.1), shiftedWittValuationTerm_root v n q.2 (y.coeff q.2)]
    refine hbd.trans (le_of_eq ?_)
    rw [map_mul, NNReal.mul_rpow, pow_add, mul_inv]
    ring
  · refine ⟨0, 0, by omega, ?_⟩
    have h0 : shiftedWittValuationTerm p v n k ((f q).coeff k) = 0 := shiftedWittValuationTerm_teich_ne v n (q.1 + q.2) k hkq _
    rw [h0, mul_zero] at hbd
    exact hbd.trans (by positivity)

theorem wAbs_teichmuller_mul_p_pow {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (n k : ℕ) (a : L) :
    wAbs v n (WittVector.teichmuller p a * (p : WittVector p L) ^ k) =
      ((((p : ℝ≥0) ^ k)⁻¹ * v a ^ ((p : ℝ) ^ (-((n : ℝ) + 2))) : ℝ≥0) : ℝ≥0∞) := by
  unfold wAbs
  apply le_antisymm
  · refine iSup_le fun j => ?_
    change ((shiftedWittValuationTerm p v n j ((WittVector.teichmuller p a * (p : WittVector p L) ^ k).coeff j) :
      ℝ≥0) : ℝ≥0∞) ≤ _
    by_cases hj : j = k
    · subst hj; rw [shiftedWittValuationTerm_teich_same]
    · rw [shiftedWittValuationTerm_teich_ne v n k j hj]; exact bot_le
  · have h := le_iSup (fun j : ℕ => ((shiftedWittValuationTerm p v n j
      ((WittVector.teichmuller p a * (p : WittVector p L) ^ k).coeff j) : ℝ≥0) : ℝ≥0∞)) k
    rw [shiftedWittValuationTerm_teich_same] at h
    exact h

theorem wAbs_mul_le_mul {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (v : Valuation L ℝ≥0) (n : ℕ) (x y : WittVector p L) :
    wAbs v n (x * y) ≤ wAbs v n x * wAbs v n y := by
  unfold wAbs
  refine iSup_le fun m => ?_
  obtain ⟨i, j, -, h⟩ := mul_coeff_bound v n m x y
  have h' : shiftedWittValuationTerm p v n m ((x * y).coeff m) ≤ shiftedWittValuationTerm p v n i (x.coeff i) * shiftedWittValuationTerm p v n j (y.coeff j) :=
    h.trans ((mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)).trans
      (le_of_eq (one_mul _)))
  calc ((shiftedWittValuationTerm p v n m ((x * y).coeff m) : ℝ≥0) : ℝ≥0∞)
      ≤ ((shiftedWittValuationTerm p v n i (x.coeff i) * shiftedWittValuationTerm p v n j (y.coeff j) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.2 h'
    _ = ((shiftedWittValuationTerm p v n i (x.coeff i) : ℝ≥0) : ℝ≥0∞) * ((shiftedWittValuationTerm p v n j (y.coeff j) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_mul _ _
    _ ≤ _ := mul_le_mul'
        (le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v n k (x.coeff k) : ℝ≥0) : ℝ≥0∞)) i)
        (le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v n k (y.coeff k) : ℝ≥0) : ℝ≥0∞)) j)

theorem nnreal_bdd_of_tendsto (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (𝓝 0)) :
    ∃ B : ℝ≥0, 1 ≤ B ∧ ∀ i, s i ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 1 one_pos)
  refine ⟨max 1 ((Finset.range N).sup s), le_max_left _ _, fun i => ?_⟩
  by_cases hi : N ≤ i
  · exact (hN i hi).le.trans (le_max_left _ _)
  · exact (Finset.le_sup (Finset.mem_range.2 (not_le.1 hi))).trans (le_max_right _ _)

theorem tendsto_mul_shift (p : ℕ) [Fact p.Prime] (s u t : ℕ → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (ht : ∀ m, ∃ i j, i + j ≤ m ∧ t m ≤ ((p : ℝ≥0) ^ (m - (i + j)))⁻¹ * (s i * u j)) :
    Tendsto t atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨B1, hB1, hs'⟩ := nnreal_bdd_of_tendsto s hs
  obtain ⟨B2, hB2, hu'⟩ := nnreal_bdd_of_tendsto u hu
  set B := max B1 B2
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (hB1.trans (le_max_left _ _))
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_of_ge (by positivity)), fun ε hε => ?_⟩
  set δ := ε / B
  have hδ : 0 < δ := div_pos hε hB0
  have hδB : δ * B = ε := div_mul_cancel₀ ε hB0.ne'
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 δ hδ)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((tendsto_order.1 hu).2 δ hδ)
  have hq : Tendsto (fun k : ℕ => ((p : ℝ≥0)⁻¹) ^ k * (B * B)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)).mul_const (B * B)
    simpa using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hq).2 ε hε)
  refine eventually_atTop.2 ⟨2 * (N1 + N2) + K, fun m hm => ?_⟩
  obtain ⟨i, j, hij, hti⟩ := ht m
  have hfac := inv_pow_le_one' p (m - (i + j))
  have hsB : s i ≤ B := (hs' i).trans (le_max_left _ _)
  have huB : u j ≤ B := (hu' j).trans (le_max_right _ _)
  have h1 : t m ≤ s i * u j :=
    hti.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans (le_of_eq (one_mul _)))
  by_cases hi : N1 ≤ i
  · calc t m ≤ s i * u j := h1
      _ ≤ s i * B := mul_le_mul_of_nonneg_left huB (by positivity)
      _ < δ * B := mul_lt_mul_of_pos_right (hN1 i hi) hB0
      _ = ε := hδB
  · by_cases hj : N2 ≤ j
    · calc t m ≤ s i * u j := h1
        _ ≤ B * u j := mul_le_mul_of_nonneg_right hsB (by positivity)
        _ < B * δ := mul_lt_mul_of_pos_left (hN2 j hj) hB0
        _ = ε := by rw [mul_comm]; exact hδB
    · push Not at hi hj
      have hpow : ((p : ℝ≥0) ^ (m - (i + j)))⁻¹ ≤ ((p : ℝ≥0)⁻¹) ^ K := by
        rw [← inv_pow]
        apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le)
        omega
      calc t m ≤ ((p : ℝ≥0) ^ (m - (i + j)))⁻¹ * (s i * u j) := hti
        _ ≤ ((p : ℝ≥0)⁻¹) ^ K * (B * B) := mul_le_mul' hpow (mul_le_mul' hsB huB)
        _ < ε := hK K le_rfl

theorem mul_mem_boundedWitt {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) {x y : WittVector p L} (hx : x ∈ AA v) (hy : y ∈ AA v) :
    x * y ∈ AA v := by
  apply tendsto_mul_shift p (wittCoeffValuationTerm v x) (wittCoeffValuationTerm v y) _ hx hy
  intro m
  obtain ⟨i, j, hij, h⟩ := mul_coeff_bound v 0 m x y
  exact ⟨i, j, hij, by simpa only [wittCoeffValuationTerm_eq_shiftedWittValuationTerm] using h⟩

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
