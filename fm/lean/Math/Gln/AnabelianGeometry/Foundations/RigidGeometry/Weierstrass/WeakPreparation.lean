import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.LeadingCoefficient
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem exists_monic_truncation (k : FinitePadicSubfield l) (a : ℕ → ℂ_[l]) (hk : ∀ n, a n ∈ k.1) (h1 : ∀ n, ‖a n‖ ≤ 1) (d : ℕ) (hd : a d = 1) :
    ∃ P : Polynomial (FiniteExtIntegers k), P.Monic ∧ P.natDegree = d ∧
      ∀ n, (P.map (FiniteExtIntegers k).subtype).coeff n = if n ≤ d then a n else 0 := by
  set Q : Polynomial (FiniteExtIntegers k) := ∑ n ∈ Finset.range d, Polynomial.C ⟨a n, hk n, h1 n⟩ * Polynomial.X ^ n with hQ
  have hQc : ∀ m, Q.coeff m = if m < d then (⟨a m, hk m, h1 m⟩ : FiniteExtIntegers k) else 0 := by
    intro m
    rw [hQ, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range d) m (fun x => (⟨a x, hk x, h1 x⟩ : FiniteExtIntegers k))]
    simp [Finset.mem_range]
  have hQd : Q.degree < d := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm; rw [hQc, if_neg (by omega)]
  have hM : (Polynomial.X ^ d + Q).Monic := Polynomial.monic_X_pow_add hQd
  refine ⟨Polynomial.X ^ d + Q, hM, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow]
  · intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, hQc]
    by_cases hn : n < d
    · rw [if_neg (by omega), if_pos hn, if_pos hn.le]; simp
    · by_cases hnd : n = d
      · subst hnd; rw [if_pos rfl, if_neg (lt_irrefl _), if_pos le_rfl, hd]; simp
      · rw [if_neg hnd, if_neg hn, if_neg (by omega)]; simp

theorem weierstrass_preparation_weak (k : FinitePadicSubfield l) (f : PowerSeries ℂ_[l]) (hfk : ∀ n, PowerSeries.coeff n f ∈ k.1)
    (hf0 : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0)) (hne : f ≠ 0) :
    ∃ (z : PowerSeries ℂ_[l]) (W : Polynomial ℂ_[l]), (∀ n, PowerSeries.coeff n z ∈ k.1) ∧
      Tendsto (fun n => PowerSeries.coeff n z) atTop (nhds 0) ∧ (∀ n, W.coeff n ∈ k.1) ∧ W ≠ 0 ∧
      f * z = (W : PowerSeries ℂ_[l]) := by
  obtain ⟨ρ, hρ0, hρ1, hgap, -⟩ := exists_norm_eq_zpow_of_finite_extension k
  have hne' : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra h; push_neg at h; exact hne (PowerSeries.ext (fun n => by simp [h n]))
  obtain ⟨d, hd0, hdmax, hdgt⟩ := exists_last_max_norm_of_tendsto_zero _ hf0 hne'
  obtain ⟨c, hc⟩ : ∃ c, c = PowerSeries.coeff d f := ⟨_, rfl⟩
  rw [← hc] at hd0 hdmax hdgt
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hd0
  have hck : c ∈ k.1 := hc ▸ hfk d
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : PowerSeries ℂ_[l], f₀ = c⁻¹ • f := ⟨_, rfl⟩
  have ha : ∀ n, PowerSeries.coeff n f₀ = c⁻¹ * PowerSeries.coeff n f := fun n => by
    rw [hf₀, PowerSeries.coeff_smul, smul_eq_mul]
  have hak : ∀ n, PowerSeries.coeff n f₀ ∈ k.1 := fun n => by
    rw [ha]; exact k.1.mul_mem (k.1.inv_mem hck) (hfk n)
  have ha1 : ∀ n, ‖PowerSeries.coeff n f₀‖ ≤ 1 := fun n => by
    rw [ha, norm_mul, norm_inv, inv_mul_le_iff₀ hcp, mul_one]; exact hdmax n
  have had : PowerSeries.coeff d f₀ = 1 := by rw [ha, ← hc]; exact inv_mul_cancel₀ hd0
  have hagt : ∀ n, d < n → ‖PowerSeries.coeff n f₀‖ ≤ ρ := fun n hn => by
    refine hgap _ (hak n) ?_
    rw [ha, norm_mul, norm_inv, inv_mul_lt_iff₀ hcp, mul_one]; exact hdgt n hn
  have ha0 : Tendsto (fun n => PowerSeries.coeff n f₀) atTop (nhds 0) := by
    simp only [ha]; simpa using hf0.const_mul c⁻¹
  obtain ⟨P, hPm, hPd, hPc⟩ := exists_monic_truncation k (fun n => PowerSeries.coeff n f₀) hak ha1 d had
  obtain ⟨Pc, hPcd⟩ : ∃ Pc : Polynomial ℂ_[l], Pc = P.map (FiniteExtIntegers k).subtype := ⟨_, rfl⟩
  rw [← hPcd] at hPc
  obtain ⟨h, hhd⟩ : ∃ h : PowerSeries ℂ_[l], h = f₀ - (Pc : PowerSeries ℂ_[l]) := ⟨_, rfl⟩
  have hhc : ∀ n, PowerSeries.coeff n h = if n ≤ d then 0 else PowerSeries.coeff n f₀ := fun n => by
    rw [hhd, map_sub, Polynomial.coeff_coe, hPc]; split_ifs <;> simp
  have hhk : ∀ n, PowerSeries.coeff n h ∈ k.1 := fun n => by
    rw [hhc]; split_ifs
    · exact k.1.zero_mem
    · exact hak n
  have hhb : ∀ n, ‖PowerSeries.coeff n h‖ ≤ ρ := fun n => by
    rw [hhc]; split_ifs with hn
    · rw [norm_zero]; exact hρ0.le
    · exact hagt n (by omega)
  have hh0 : Tendsto (fun n => PowerSeries.coeff n h) atTop (nhds 0) := by
    refine ha0.congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    rw [hhc, if_neg (by omega)]
  have hPc' : (Pc : PowerSeries ℂ_[l]) = f₀ - h := by rw [hhd]; ring
  have hdiv := tate_division_by_monic k P hPm
  simp only [hPd, ← hPcd] at hdiv
  choose Dq Dr hq1 hq2 hq3 hr1 hr2 hr3 hDe using hdiv
  have hpow : ∀ K : ℕ, 0 ≤ ρ ^ K := fun K => pow_nonneg hρ0.le K
  have hρt : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  let S : ℕ → Type := fun K => {g : PowerSeries ℂ_[l] // (∀ n, PowerSeries.coeff n g ∈ k.1) ∧
      Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0) ∧ ∀ n, ‖PowerSeries.coeff n g‖ ≤ ρ ^ K}
  let step : (K : ℕ) → S K → S (K + 1) := fun K g =>
    ⟨-(Dq g.1 g.2.1 g.2.2.1 (ρ ^ K) (hpow K) g.2.2.2 * h),
      fun n => by rw [map_neg]; exact k.1.neg_mem (coeff_mul_mem_field k (hq1 _ _ _ _ _ _) hhk n),
      by simpa using (tendsto_coeff_mul_zero (hq2 _ _ _ _ _ _) hh0).neg,
      fun n => by
        rw [map_neg, norm_neg, pow_succ]
        exact norm_coeff_mul_le₂ (hpow K) hρ0.le (hq3 _ _ _ _ _ _) hhb n⟩
  have hXk : ∀ n, PowerSeries.coeff n (PowerSeries.X ^ d : PowerSeries ℂ_[l]) ∈ k.1 := fun n => by
    rw [PowerSeries.coeff_X_pow]; split_ifs
    · exact k.1.one_mem
    · exact k.1.zero_mem
  have hX0 : Tendsto (fun n => PowerSeries.coeff n (PowerSeries.X ^ d : PowerSeries ℂ_[l])) atTop (nhds 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  have hXb : ∀ n, ‖PowerSeries.coeff n (PowerSeries.X ^ d : PowerSeries ℂ_[l])‖ ≤ ρ ^ 0 := fun n => by
    rw [PowerSeries.coeff_X_pow, pow_zero]; split_ifs <;> simp
  let base : S 0 := ⟨PowerSeries.X ^ d, hXk, hX0, hXb⟩
  obtain ⟨G, hG0, hGs⟩ : ∃ G : (K : ℕ) → S K, G 0 = base ∧ ∀ K, G (K + 1) = step K (G K) :=
    ⟨fun K => Nat.rec (motive := S) base step K, rfl, fun _ => rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℕ → PowerSeries ℂ_[l], ∀ K, q K = Dq (G K).1 (G K).2.1 (G K).2.2.1 (ρ ^ K) (hpow K) (G K).2.2.2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℕ → Polynomial ℂ_[l], ∀ K, r K = Dr (G K).1 (G K).2.1 (G K).2.2.1 (ρ ^ K) (hpow K) (G K).2.2.2 :=
    ⟨_, fun _ => rfl⟩
  have hqk : ∀ K n, PowerSeries.coeff n (q K) ∈ k.1 := fun K n => by rw [hqd]; exact hq1 _ _ _ _ _ _ n
  have hq0 : ∀ K, Tendsto (fun n => PowerSeries.coeff n (q K)) atTop (nhds 0) := fun K => by rw [hqd]; exact hq2 _ _ _ _ _ _
  have hqb : ∀ K n, ‖PowerSeries.coeff n (q K)‖ ≤ ρ ^ K := fun K n => by rw [hqd]; exact hq3 _ _ _ _ _ _ n
  have hrk : ∀ K n, (r K).coeff n ∈ k.1 := fun K n => by rw [hrd]; exact hr1 _ _ _ _ _ _ n
  have hrb : ∀ K n, ‖(r K).coeff n‖ ≤ ρ ^ K := fun K n => by rw [hrd]; exact hr2 _ _ _ _ _ _ n
  have hrz : ∀ K n, d ≤ n → (r K).coeff n = 0 := fun K n hn => by rw [hrd]; exact hr3 _ _ _ _ _ _ n hn
  have hEq : ∀ K, (G K).1 = q K * (Pc : PowerSeries ℂ_[l]) + (r K : PowerSeries ℂ_[l]) := fun K => by
    rw [hqd, hrd]; exact hDe _ _ _ _ _ _
  have hNext : ∀ K, (G (K + 1)).1 = -(q K * h) := fun K => by rw [hGs, hqd]
  have hGb : ∀ K n, ‖PowerSeries.coeff n (G K).1‖ ≤ ρ ^ K := fun K n => (G K).2.2.2 n
  have hstep : ∀ K n, PowerSeries.coeff n (G K).1 = PowerSeries.coeff n (q K * f₀) + (r K).coeff n +
      PowerSeries.coeff n (G (K + 1)).1 := fun K n => by
    rw [hNext, hEq K, hPc', mul_sub, map_add, map_sub, map_neg, Polynomial.coeff_coe]; ring
  have hG0' : (G 0).1 = PowerSeries.X ^ d := by rw [hG0]
  have htele : ∀ n N, PowerSeries.coeff n (PowerSeries.X ^ d : PowerSeries ℂ_[l]) =
      ∑ K ∈ Finset.range N, (PowerSeries.coeff n (q K * f₀) + (r K).coeff n) + PowerSeries.coeff n (G N).1 := by
    intro n N
    induction N with
    | zero => rw [Finset.sum_range_zero, zero_add, hG0']
    | succ N ih => rw [Finset.sum_range_succ, ih, hstep N n]; ring
  have hqf : ∀ K n, ‖PowerSeries.coeff n (q K * f₀)‖ ≤ ρ ^ K := fun K n => by
    have := norm_coeff_mul_le₂ (hpow K) zero_le_one (hqb K) ha1 n; rwa [mul_one] at this
  have hsq : ∀ n, Summable fun K => PowerSeries.coeff n (q K * f₀) := fun n =>
    padicComplex_summable_of_tendsto_zero (squeeze_zero_norm (fun K => hqf K n) hρt)
  have hsr : ∀ n, Summable fun K => (r K).coeff n := fun n =>
    padicComplex_summable_of_tendsto_zero (squeeze_zero_norm (fun K => hrb K n) hρt)
  have hlim : ∀ n, PowerSeries.coeff n (PowerSeries.X ^ d : PowerSeries ℂ_[l]) =
      ∑' K, PowerSeries.coeff n (q K * f₀) + ∑' K, (r K).coeff n := by
    intro n
    rw [← Summable.tsum_add (hsq n) (hsr n)]
    have hs := (Summable.add (hsq n) (hsr n)).hasSum.tendsto_sum_nat
    have hg := squeeze_zero_norm (fun N => hGb N n) hρt
    have h2 := hs.add hg
    rw [add_zero] at h2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr (fun N => (htele n N))) h2
  obtain ⟨Qs, hQs⟩ : ∃ Qs : PowerSeries ℂ_[l], Qs = PowerSeries.mk fun m => ∑' K, PowerSeries.coeff m (q K) := ⟨_, rfl⟩
  have hQsc : ∀ m, PowerSeries.coeff m Qs = ∑' K, PowerSeries.coeff m (q K) := fun m => by rw [hQs, PowerSeries.coeff_mk]
  have hQf : ∀ n, PowerSeries.coeff n (Qs * f₀) = ∑' K, PowerSeries.coeff n (q K * f₀) := by
    intro n
    have hsm : ∀ p : ℕ × ℕ, Summable fun K => PowerSeries.coeff p.1 (q K) * PowerSeries.coeff p.2 f₀ := fun p =>
      (padicComplex_summable_of_tendsto_zero (squeeze_zero_norm (fun K => hqb K p.1) hρt)).mul_right _
    rw [PowerSeries.coeff_mul]
    simp only [hQsc]
    rw [Finset.sum_congr rfl (fun p _ => (tsum_mul_right).symm), ← Summable.tsum_finsetSum (fun p _ => hsm p)]
    congr 1; funext K; rw [PowerSeries.coeff_mul]
  obtain ⟨Rp, hRp⟩ : ∃ Rp : Polynomial ℂ_[l], Rp = ∑ m ∈ Finset.range d, Polynomial.C (∑' K, (r K).coeff m) * Polynomial.X ^ m :=
    ⟨_, rfl⟩
  have hRpc : ∀ m, Rp.coeff m = ∑' K, (r K).coeff m := by
    intro m
    rw [hRp, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range d) m (fun x => ∑' K, (r K).coeff x)]
    split_ifs with hm
    · rfl
    · have : (fun K => (r K).coeff m) = fun _ => 0 := funext fun K => hrz K m (by rw [Finset.mem_range] at hm; omega)
      rw [this, tsum_zero]
  have hmain : (PowerSeries.X ^ d : PowerSeries ℂ_[l]) = Qs * f₀ + (Rp : PowerSeries ℂ_[l]) := by
    ext n; rw [hlim, map_add, hQf, Polynomial.coeff_coe, hRpc]
  have hRd : Rp.coeff d = 0 := by rw [hRpc]; simp [hrz _ d le_rfl]
  refine ⟨c⁻¹ • Qs, Polynomial.X ^ d - Rp, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rw [PowerSeries.coeff_smul, smul_eq_mul, hQsc]
    exact k.1.mul_mem (k.1.inv_mem hck) (tsum_mem_finite_extension k (fun K => hqk K n))
  · simp only [PowerSeries.coeff_smul, smul_eq_mul]
    have hQ0 : Tendsto (fun n => PowerSeries.coeff n Qs) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ1
      have hev : ∀ᶠ n in atTop, ∀ K ∈ Finset.range K0, ‖PowerSeries.coeff n (q K)‖ < ε / 2 :=
        (Filter.eventually_all_finset _).2 (fun K _ => by
          have := (tendsto_zero_iff_norm_tendsto_zero.1 (hq0 K)).eventually (gt_mem_nhds (half_pos hε))
          exact this)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right, hQsc]
      have : ‖∑' K, PowerSeries.coeff n (q K)‖ ≤ ε / 2 := padicComplex_norm_tsum_le (by linarith) (fun K => by
        by_cases hK : K < K0
        · exact (hN n hn K (Finset.mem_range.2 hK)).le
        · exact (hqb K n).trans ((pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)).trans hK0.le))
      linarith
    simpa using hQ0.const_mul c⁻¹
  · intro n; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hRpc]
    refine k.1.sub_mem ?_ (tsum_mem_finite_extension k (fun K => hrk K n))
    split_ifs
    · exact k.1.one_mem
    · exact k.1.zero_mem
  · intro hW
    have := congrArg (fun p : Polynomial ℂ_[l] => p.coeff d) hW
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl, hRd, sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  · rw [mul_smul_comm, ← smul_mul_assoc, ← hf₀, mul_comm, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, hmain]
    ring
end
end PadicSections.G.LocalCurveModels
