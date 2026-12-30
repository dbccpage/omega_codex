import Gln.GaussianModel.AllRanks.SmallDirections.Chebyshev
import Gln.GaussianModel.AllRanks.SmallDirections.MahlerShortBasis

namespace Grand.SmallDir

open NumberField IsDedekindDomain Real Finset Filter Weil Scalar Matrix
open scoped BigOperators

variable {n : ℕ} {C X : ℝ} {K : Type} [Field K] [NumberField K]

structure Exceptional (S : SmallDir n C X K) (M : ℝ) (v : Place K) (b : Matrix (Fin n) (Fin n) ℤ) (ρ : ℝ) : Prop where
  prime : (char v).Prime
  char_mem : (char v : ℝ) ∈ Set.Icc (X ^ n / M) (X ^ n)
  det : |b.det| = char v
  entry_le (i j) : |(b i j : ℝ)| ≤ M * X
  pos : 0 < ρ
  off (t : Fin n → ℤ) : t ∉ Set.range b.mulVec → abv v (S.site fun i => t i) = ρ
  on (m : Fin n → ℤ) : m ≠ 0 → ∃ e ∈ Set.Icc M⁻¹ (M * ‖m‖ ^ (n + 3)), abv v (S.site fun i => (b *ᵥ m) i) = ρ * abv v (char v) ^ e

theorem le_deg_depth (S : SmallDir n C X K) (inj : Function.Injective S.site) : (exp (-(2 * C + 1)) / 4) ^ n * X ^ n ≤ deg S.depth + 1 := by
  have x := S.pos
  have y : 0 ≤ exp (-(2 * C + 1)) / 2 * X := by positivity
  have ne := cube_nonempty (n := n) y
  refine le_trans ?_ ((le_card_cube (n := n) y).trans ((one_le_div (mod_cast ne.card_pos)).1 (sub_nonneg.1 ?_)))
  · rw [← mul_pow]; gcongr 1; linarith
  refine (deg_nonneg (D := S.energy (cube n (exp (-(2 * C + 1)) / 2 * X)) S.int) (S.dual_nonneg fun _ => sq_nonneg _)).trans ?_
  simp only [S.energy_eq S.int_mem_members, deg_expect, ← map_sub S.int]
  refine expect_le ne fun s a => (expect_le_expect (g := fun t => (if t = s then deg S.depth + 1 else 0) - 1) fun t b => ?_).trans_eq
    (by rw [expect_sub_distrib, expect_const ne, expect_eq_sum_div_card, sum_ite_eq_of_mem' _ _ _ a])
  split_ifs with e
  · simpa using deg_mono ((le_abs_self _).trans (S.abs_bias_le _))
  have z := (map_ne_zero_iff _ (S.int_injective inj)).2 (sub_ne_zero.2 e)
  have : S.rest (S.int (t - s)) ≤ S.cap - (C + 1) • infty K := by
    rintro (σ | 𝔭)
    · have : abv (.inl σ) (S.int (t - s)) ≤ exp (C + -(2 * C + 1)) := by
        grw [abv_inl, norm_embedding_le_house, house_int_le, norm_sub_le, (mem_cube y).1 a, (mem_cube y).1 b, exp_add C]; exact le_of_eq (by field)
      have := abv_le_exp.1 this z
      simp only [FewResiduesSubgroup.rest, FewResiduesSubgroup.bias, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, times_apply, S.depth_inl, infty_inl, smul_eq_mul]
      linarith [show 0 ≤ S.cap (.inl σ) from S.cap_nonneg _]
    · simpa using S.rest_le (S.int_mem_members _) z (.inr 𝔭)
  have := deg_mono this
  simp only [FewResiduesSubgroup.rest, deg.map_add, deg.map_sub, deg.map_smul, deg_logs, deg_infty, smul_eq_mul] at this; linarith [S.deg_cap]

variable (n) in
theorem exists_growth : ∃ A > (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K) (s : Finset (Place K)), ∃ T ≥ 0, deg T ≤ A * C * X ^ n ∧
    ∀ v ∈ s, ∀ R ≥ (0 : ℝ), ∀ t, ‖t‖ ≤ R * X → |logs (S.int t) v| ≤ (R + 1) ^ (n + 3) * T v := by
  classical
  have sum : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (summable_nat_pow_inv.2 one_lt_two)
  have := sum.tsum_pos (fun _ => by positivity) 0 (by simp)
  refine ⟨(∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹) * (80 * 100 ^ n + 3), by positivity, fun {K _ _ C X} S s => ?_⟩
  have c := S.const_nonneg
  have x := S.pos
  choose D p d l using fun k : ℕ => S.exists_cube (R := k + 1) (zero_mem _) (by simp) one_ne_zero
  have q (v k) : 0 ≤ D k v / (k + 1) ^ (n + 3) := div_nonneg (p k v) (by positivity)
  have dim : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  have le (k : ℕ) : ∑ v ∈ s, D k v / (k + 1) ^ (n + 3) ≤ (((k : ℝ) + 1) ^ 2)⁻¹ * ((80 * 100 ^ n + 3) * C * X ^ n * Module.finrank ℚ K) := by
    have := d k
    rw [deg_eq_sum (s := s ∪ (D k).support) (by simp +contextual), div_le_iff₀ dim] at this
    grw [← sum_div, (sum_le_sum_of_subset_of_nonneg subset_union_left fun v _ _ => p k v).trans this]; exact le_of_eq (by simp [house]; field)
  have each (v) (m : v ∈ s) := (sum.mul_right _).of_nonneg_of_le (q v) fun k => (single_le_sum (fun v _ => q v k) m).trans (le k)
  refine ⟨.indicator s fun v _ => ∑' k, D k v / (k + 1) ^ (n + 3), fun v => by simp only [Finsupp.indicator_apply]; split_ifs; exacts [tsum_nonneg (q v), le_rfl], ?_,
    fun v m R r t h => ?_⟩
  · grw [deg_eq_sum (s := s) (by simp +contextual), div_le_iff₀ dim, sum_congr rfl fun v m => Finsupp.indicator_of_mem m fun v _ => ∑' k, D k v / (k + 1) ^ (n + 3),
      hasSum_le le (hasSum_sum fun v m => (each v m).hasSum) (sum.hasSum.mul_right _)]; exact le_of_eq (by ring)
  have a := l ⌊R⌋₊ t ((mem_cube (by positivity)).2 (by grw [h, ← Nat.lt_floor_add_one]; simp)) v
  have := q v ⌊R⌋₊
  grw [Finsupp.indicator_of_mem m, ← (each v m).le_tsum ⌊R⌋₊ fun k _ => q v k, ← show (⌊R⌋₊ : ℝ) + 1 ≤ R + 1 by linarith [Nat.floor_le r], mul_div_cancel₀ _ (by positivity)]
  simpa [frac, int_eq] using a

noncomputable def residue (S : SmallDir n C X K) (v : Place K) : (Fin n → ℤ) →+ ZMod (char v) := (S.resHom v).comp (S.int.codRestrict _ S.int_mem_members)

theorem residue_apply (S : SmallDir n C X K) (v t) : S.residue v t = S.res v (S.int t) := rfl

theorem exact_of_depth (S : SmallDir n C X K) {𝔭 u} (z : S.int u ≠ 0) (h : 4 * (S.cap + |logs (S.int u)|) (.inr 𝔭) < S.depth (.inr 𝔭)) :
    S.residue (.inr 𝔭) u ≠ 0 ∧ (∀ t, S.residue (.inr 𝔭) t = 0 → abv (.inr 𝔭) (S.int t) ≤ exp (logs (S.int u) (.inr 𝔭) - S.depth (.inr 𝔭) / 4)) ∧
      ∀ t, S.residue (.inr 𝔭) t ≠ 0 → abv (.inr 𝔭) (S.int t) = abv (.inr 𝔭) (S.int u) := by
  rw [Finsupp.add_apply, Weil.abs_apply] at h
  have p : 0 < S.depth (.inr 𝔭) := by linarith [abs_nonneg (logs (S.int u) (.inr 𝔭)), show 0 ≤ S.cap (.inr 𝔭) from S.cap_nonneg _]
  have le (t) (e : S.residue (.inr 𝔭) t = 0) : abv (.inr 𝔭) (S.int t) ≤ exp (logs (S.int u) (.inr 𝔭) - S.depth (.inr 𝔭) / 4) := by
    grw [S.abv_le 𝔭 (S.int_mem_members t), ← residue_apply, e, hit, show (char (.inr 𝔭) : ℝ)⁻¹ ≤ 2⁻¹ from inv_anti₀ two_pos (mod_cast (char_prime 𝔭).two_le)]
    simp; linarith [neg_abs_le (logs (S.int u) (.inr 𝔭))]
  have lt (t) (e : S.residue (.inr 𝔭) t = 0) : abv (.inr 𝔭) (S.int t) < abv (.inr 𝔭) (S.int u) :=
    (le t e).trans_lt ((lt_log_iff_exp_lt ((abv _).pos z)).1 (by simpa [logs_apply]))
  have ne : S.residue (.inr 𝔭) u ≠ 0 := fun e => (lt u e).false
  refine ⟨ne, le, fun t e => ?_⟩
  obtain ⟨k, q⟩ := ZMod.intCast_surjective (S.residue (.inr 𝔭) t / S.residue (.inr 𝔭) u)
  have : abv (.inr 𝔭) (k : K) = 1 := (abv_int_le 𝔭 k).antisymm (not_lt.1 (by simp [abv_int_lt_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, q, e, ne]))
  have : abv (.inr 𝔭) (S.int (k • u)) = abv (.inr 𝔭) (S.int u) := by rw [map_zsmul]; simp [this]
  rw [← this, ← (ultra 𝔭).add_eq_left_of_lt (abv _).map_neg ((lt (t - k • u) (by rw [map_sub, map_zsmul]; simp [q, ne])).trans_eq this.symm), ← map_add, add_sub_cancel]

variable (n) in
theorem exceptional_of_depth [NeZero n] {η : ℝ} (e : 0 < η) : ∀ᶠ M in atTop, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K) (v),
    Function.Injective S.site → 4 * (S.cap + |logs (S.int (Pi.single 0 1))|) v < S.depth v → η * primes K (X ^ n) v < S.depth v → primes K (η * X ^ n) v < S.depth v →
    η * X ^ n * S.energy (cube n (2 * X)) S.int v < S.depth v → (∀ R ≥ (0 : ℝ), ∀ t, ‖t‖ ≤ R * X → |logs (S.int t) v| ≤ (R + 1) ^ (n + 3) * (S.depth v / η)) →
    ∃ b ρ, S.Exceptional M v b ρ := by
  obtain ⟨L, big⟩ := exists_nat_gt (2 / η * 50 ^ n)
  obtain ⟨B, short⟩ := exists_short_basis n (L := L) (Nat.one_le_cast.2 (Nat.cast_pos.1 (lt_trans (by positivity) big)))
  filter_upwards [eventually_ge_atTop |B|, eventually_ge_atTop (4 / η), eventually_ge_atTop (2 * (n * |B| + 1 + 1) ^ (n + 3) / η)]
    with M m₁ m₂ m₃ K _ _ C X S v inj slack deep large energy growth
  have x := S.pos
  have pos : 0 < S.depth v := (primes_nonneg _ v).trans_lt large
  have le : S.depth v ≤ _ := S.depth_le v
  have hi : (char v : ℝ) ≤ X ^ n := by_contra fun h => pos.not_ge (by simpa only [primes_apply, h, ↓reduceIte] using le)
  simp only [primes_apply, hi, ↓reduceIte] at le deep large
  have lo : η * X ^ n < char v := not_le.1 fun h => le.not_gt (by simpa [h] using large)
  rcases v with σ | 𝔭
  · simp at pos
  have ne {t} (z : t ≠ 0) := (map_ne_zero_iff _ (S.int_injective inj)).2 z
  obtain ⟨lead, on, off⟩ := S.exact_of_depth (ne (by simp)) slack
  obtain ⟨a, det, range⟩ := exists_matrix _ lead
  have nz {b : Matrix (Fin n) (Fin n) ℤ} (d : |b.det| = char (.inr 𝔭)) {m} (z : m ≠ 0) : b *ᵥ m ≠ 0 :=
    mt (eq_zero_of_mulVec_eq_zero (abs_ne_zero.1 (d ▸ NeZero.ne _))) z
  obtain ⟨b, d, same, entry⟩ := short X x a (by simpa [det]) fun m z => le_of_not_ge fun l => by
    have c := le_collisions _ S.one_le (nz (by simp [det]) z) ((range _).1 ⟨m, rfl⟩) l
    simp only [S.energy_eq S.int_mem_members, expect_at, FewResiduesSubgroup.bias, times_apply, ← mul_expect, ← map_sub S.int, ← residue_apply] at energy
    rw [mul_left_comm, mul_lt_iff_lt_one_right pos, ← lt_div_iff₀' (by positivity)] at energy
    grw [energy, ← lo, div_lt_iff₀ (by positivity), mul_pow] at c; exact big.not_gt (c.trans_eq (by field))
  rw [det, Nat.abs_cast] at d; rw [← same] at range
  have ρ := (abv (.inr 𝔭)).pos (ne (t := Pi.single 0 1) (by simp))
  refine ⟨b, _, char_prime 𝔭, ⟨by grw [← m₂, ← lo]; field_simp; norm_num, hi⟩, d, fun i j => by grw [entry, le_abs_self B, m₁], ρ,
    fun t h => off t ((range t).not.1 h), fun m z => ?_⟩
  have q := pos.trans_le le
  refine ⟨(logs (S.int (Pi.single 0 1)) (.inr 𝔭) - logs (S.int (b *ᵥ m)) (.inr 𝔭)) / zeros K (char (.inr 𝔭)) (.inr 𝔭), ⟨?_, ?_⟩, ?_⟩
  · grw [← m₂, le_div_iff₀ q, inv_div]; linarith [abv_le_exp.1 (on _ ((range _).1 ⟨m, rfl⟩)) (ne (nz d z))]
  · have one : 1 ≤ ‖m‖ := (Function.ne_iff.1 z).elim fun i z => le_trans (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs z) (norm_le_pi_norm m i)
    have bound {t} (l : ‖t‖ ≤ (n * |B| + 1) * ‖m‖ * X) : |logs (S.int t) (.inr 𝔭)| ≤ M * ‖m‖ ^ (n + 3) * zeros K (char (.inr 𝔭)) (.inr 𝔭) / 2 := by
      grw [growth _ (by positivity) t l, le, ← m₃, show (n * |B| + 1) * ‖m‖ + 1 ≤ (n * |B| + 1 + 1) * ‖m‖ by linarith, mul_pow]; exact le_of_eq (by ring)
    have u := @bound (Pi.single 0 1) (by grw [Pi.norm_single, ← one, ← S.one_le]; simp; positivity)
    have w := @bound (b *ᵥ m) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      grw [mulVec, dotProduct, norm_sum_le_of_le univ fun j _ => norm_mul_le_of_le (a₁ := b i j) (entry i j) (norm_le_pi_norm m j), ← le_abs_self B]
      simp; nlinarith only [x, one])
    rw [div_le_iff₀ q]; linarith only [(abs_le.1 u).2, (abs_le.1 w).1]
  rw [rpow_def_of_pos ((abv _).pos (NeZero.ne _)), ← neg_neg (log _), ← zeros_inr, neg_mul, mul_div_cancel₀ _ q.ne', neg_sub, exp_sub, logs_apply, logs_apply,
    exp_log ρ, exp_log ((abv _).pos (ne (nz d z))), mul_div_cancel₀ _ ρ.ne', int_eq]

theorem exists_exceptional (n : ℕ) [NeZero n] (C : ℝ) : ∃ M ≥ (1 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ {K : Type} [Field K] [NumberField K] (S : SmallDir n C X K),
    Function.Injective S.site → ∃ P : Finset (Place K), X ^ n / M ≤ ∑ v ∈ P, zeros K (char v) v / Module.finrank ℚ K ∧
      ∀ v ∈ P, ∃ b ρ, S.Exceptional M v b ρ := by
  classical
  obtain ⟨A, -, growth⟩ := exists_growth n
  obtain ⟨B, -, triv⟩ := deg_logs_le n
  have depth := @le_deg_depth n C
  have pc : 0 < (exp (-(2 * C + 1)) / 4) ^ n := by positivity
  generalize (exp (-(2 * C + 1)) / 4) ^ n = c at depth pc
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (half_pos pc) (7 + A * C + (4 * C + 2 * log⁺ 4 + 6 * 2 ^ n))
  obtain ⟨M, one, big, good⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (2 / c)).and (exceptional_of_depth n e))).exists
  refine ⟨M, one, ?_⟩
  filter_upwards [(tendsto_pow_atTop (NeZero.ne n)).eventually (((Asymptotics.isLittleO_const_id_atTop (20 * C + 8 * B + 1)).add
    (isLittleO_log_id_atTop.const_mul_left 8)).bound e)] with X late K _ _ S inj
  have x := pow_pos S.pos n
  obtain ⟨T, pT, dT, le⟩ := growth S S.depth.support
  let E := S.energy (cube n (2 * X)) S.int
  let U := S.cap + |logs (S.int (Pi.single 0 1))|
  let D := S.depth - ((4 : ℝ) • U + η • primes K (X ^ n) + primes K (η * X ^ n) + (η * X ^ n) • E + η • T)
  have parts (v) : D v = S.depth v - (4 * U v + η * primes K (X ^ n) v + primes K (η * X ^ n) v + η * X ^ n * E v + η * T v) ∧
      0 ≤ U v ∧ 0 ≤ η * primes K (X ^ n) v ∧ 0 ≤ primes K (η * X ^ n) v ∧ 0 ≤ η * X ^ n * E v ∧ 0 ≤ η * T v :=
    ⟨rfl, add_nonneg S.cap_nonneg (abs_nonneg _) v, mul_nonneg e.le (primes_nonneg _ v), primes_nonneg _ v,
      mul_nonneg (by positivity) (S.dual_nonneg (fun _ => sq_nonneg _) v), mul_nonneg e.le (pT v)⟩
  refine ⟨{v ∈ D.support | 0 < D v}, le_trans (b := deg D) ?_ ?_, fun v m => ?_⟩
  · have a := triv S _ (S.int_mem_members (Pi.single 0 1))
    grw [S.posLog_int_le (R := 1) (by simpa [Pi.norm_single] using S.one_le), posLog_one] at a
    have b : deg E ≤ 4 * C + 2 * log⁺ 4 + 6 * 2 ^ n := by simpa only [one_smul] using S.deg_energy_le' (Y := 2 * X) (R := 4) one_ne_zero (by linarith [S.pos]) (by simp; linarith)
    rw [id, norm_of_nonneg x.le, log_pow] at late
    simp only [D, U, deg.map_add, deg.map_sub, deg.map_smul, smul_eq_mul]
    grw [← big, a, b, dT, deg_primes_le x.le, deg_primes_le (by positivity), S.deg_cap, div_div_eq_mul_div]
    linarith [depth S inj, (abs_le.1 late).2, mul_lt_mul_of_pos_right small x]
  · rw [deg_eq_sum (s := D.support) (by simp), ← sum_div, sum_filter]; gcongr with v
    have : primes K (X ^ n) v ≤ zeros K (char v) v := by rw [primes_apply]; split_ifs; exacts [le_rfl, zeros_nonneg _ v]
    obtain ⟨_, _, _, _, _, _⟩ := parts v
    split_ifs <;> linarith [show S.depth v ≤ _ from S.depth_le v]
  obtain ⟨_, _, _, _, _, _⟩ := parts v
  have := (mem_filter.1 m).2
  refine good S v inj (show 4 * U v < _ by linarith) (by linarith) (by linarith) (show _ * E v < _ by linarith) fun R r t l => ?_
  grw [le v (Finsupp.mem_support_iff.2 (by linarith)) R r t l, (le_div_iff₀' e).2 (show η * T v ≤ S.depth v by linarith)]

end Grand.SmallDir
