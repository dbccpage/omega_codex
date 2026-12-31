import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_rat_power_family_strictMono_norm {p : ℕ} [Fact p.Prime] {ϖ : Qb p} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) : ∃ w : ℚ → Qb p, (∀ e e', w (e + e') = w e * w e') ∧ (∀ e (n : ℕ), w (n * e) = w e ^ n) ∧ (∀ n : ℤ, w n = ϖ⁻¹ ^ n) ∧ StrictMono (‖w ·‖) := by
  let _ : DivisibleBy (Additive (Qb p)ˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {k} e x => by
    obtain ⟨y, t⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : Qb p) (Nat.pos_of_ne_zero e)
    exact ⟨.ofMul (Units.mk0 y fun s => x.toMul.ne_zero (by rw [← t, s, zero_pow e])), Additive.toMul.injective (Units.ext (by simpa using t))⟩
  let _ : DivisibleBy (Additive (Qb p)ˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨h, e⟩ := (Module.Baer.of_divisible (Additive (Qb p)ˣ)).extension_property_addMonoidHom (Int.castAddHom ℚ) Int.cast_injective (zmultiplesHom _ (.ofMul (Units.mk0 ϖ h0)⁻¹))
  have k : ∀ n : ℤ, ((h n).toMul : Qb p) = ϖ⁻¹ ^ n := fun n => by rw [show h n = _ from DFunLike.congr_fun e n]; simp
  let φ : ℚ →+ ℝ := .mk' (fun e => Real.log ‖((h e).toMul : Qb p)‖) fun a b => by simp [Real.log_mul]
  have u : 0 < φ 1 := Real.log_pos (by rw [show h 1 = h (1 : ℤ) from rfl, k, zpow_one, norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1)
  refine ⟨fun e => (h e).toMul, by simp, fun e n => by beta_reduce; rw [← nsmul_eq_mul, map_nsmul]; simp, k, fun a b l => (Real.log_lt_log_iff (by simp) (by simp)).1 (show φ a < φ b from ?_)⟩
  rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, map_rat_smul, map_rat_smul]
  exact smul_lt_smul_of_pos_right l u
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} {ζ : Qb p}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (z : IsPrimitiveRoot ζ p) {T : ℝ} (T1 : 1 < T) (T2 : ‖ζ - 1‖ * T ^ 2 ≤ 1)
include na vc z T1 T2
theorem normalFormCondition_of_discrete_subfield {N : Subfield F} {ϖ : Qb p} (le : N ≤ L.toSubfield) (mϖ : algebraMap _ F ϖ ∈ N) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (ds : ∀ x ∈ N, v x < 1 → v x ≤ ‖ϖ‖)
    (rt : ∀ b ∈ N, v b ≤ 1 → ¬ ResidueNotPthPower v L b → ∃ c ∈ N, v c ≤ 1 ∧ v (b - c ^ p) < 1) (cs : ∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap (Qb p) F c) < 1)
    {n : ℤ} (hn : ‖ϖ⁻¹ ^ n‖ ≤ T) {b : F} (mb : b ∈ N) (b1 : v b ≤ 1) : normalFormCondition v L ζ (ϖ⁻¹ ^ n • b) := by
  have pp : p.Prime := Fact.out
  have q2 : (2 : ℚ) ≤ p := by exact_mod_cast pp.two_le
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_rat_power_family_strictMono_norm h0 h1
  have wb : ∀ e b, v b ≤ 1 → v (w e • b) ≤ ‖w e‖ := fun e b h => by rw [abv_smul_eq_norm_mul vc]; exact mul_le_of_le_one_right (norm_nonneg _) h
  have w0 : ‖w 0‖ = 1 := by simpa using congrArg norm (w3 0)
  have wϖ : w 1 = ϖ⁻¹ := by simpa using w3 1
  have ro : ∀ a b, v a ≤ T → b ∈ L → v b ≤ 1 → ∀ (k : ℕ) e, 0 ≤ e → ‖w e‖ ≤ T → normalFormCondition v L ζ (w (e / p ^ k) • b + a) → normalFormCondition v L ζ (w e • b ^ p ^ k + a) := fun a b h m o k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro e e0 t g
      have u : (w (e / p) • b ^ p ^ k) ^ p = w e • b ^ p ^ (k + 1) := by rw [smul_pow, ← w2, mul_div_cancel₀ _ (by positivity), ← pow_mul, ← pow_succ]
      have u1 := (wb e _ ((integralElementsSubring₂ na).pow_mem o (p ^ (k + 1)))).trans t
      refine normalFormCondition_of_sub_pow_add na vc z T1 T2 (abv_add_le_of_le_of_le na u1 h) (L.smul_mem (pow_mem m _)) (by rwa [← v.map_pow, u]) ?_
      rw [u, add_sub_cancel_left, add_comm]
      exact ih _ (by positivity) ((w4.monotone (div_le_self e0 (by linarith))).trans t) (by rwa [div_div, ← pow_succ'])
  suffices ∀ (μ : ℕ) (S : Multiset (ℕ × ℚ × F)), (S.map fun x => if x.1 = 0 then 2 else 3 ^ x.1).sum = μ → (∀ x ∈ S, x.2.2 ∈ N ∧ v x.2.2 ≤ 1 ∧ ‖w x.2.1‖ ≤ T ∧ x.2.1 ≤ (max x.1 1 : ℕ) ∧ (x.1 = 0 → ResidueNotPthPower v L x.2.2)) →
      normalFormCondition v L ζ (S.map fun x => w x.2.1 • x.2.2).sum by
    simpa [w3] using this _ {(n.toNat + 1, (n : ℚ), b)} rfl (by
      simp only [Multiset.mem_singleton, forall_eq, w3]
      exact ⟨mb, b1, hn, by exact_mod_cast (by omega : n ≤ (max (n.toNat + 1) 1 : ℕ)), nofun⟩)
  intro μ
  induction μ using Nat.strong_induction_on with | _ μ ih =>
  rintro S rfl h
  replace ih := fun S' l => ih _ l S' rfl
  by_cases! s1 : ∀ x ∈ S, x.2.1 ≤ 0
  · exact fun c m o => hasNormalForm_one_add_smul m (by simpa using abv_add_le_of_le_of_le na o (abv_multiset_sum_induction na (R := (· ≤ 1)) zero_le_one S (fun _ _ => le_trans) fun x l => (wb _ _ (h x l).2.1).trans ((w4.monotone (s1 x l)).trans_eq w0)))
  obtain ⟨x₀, s0, s1⟩ := s1
  obtain ⟨⟨n, e, b⟩, m, top⟩ := Multiset.exists_max_image (fun x => x.2.1) (s := S) (by rintro rfl; simp at s0)
  replace s1 : 0 < e := s1.trans_le (top _ s0)
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem m
  simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons] at h top ih ⊢
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, h⟩ := h
  by_cases s2 : ∃ x ∈ S, x.2.1 = e
  · obtain ⟨⟨n', e', b'⟩, m', rfl⟩ := s2
    obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem m'
    simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons] at h ih ⊢
    have := ih ((max (max n n') 1, e', b + b') ::ₘ S) ?_ (Multiset.forall_mem_cons.2 ⟨⟨add_mem a1 h.1.1, abv_add_le_of_le_of_le na a2 h.1.2.1, a3, a4.trans (by exact_mod_cast (by omega)), fun o => by omega⟩, h.2⟩)
    · simpa [add_assoc] using this
    simp only [Multiset.map_cons, Multiset.sum_cons, ← add_assoc, add_lt_add_iff_right]
    have := Nat.pos_of_ne_zero (pow_ne_zero n three_ne_zero)
    have := Nat.pos_of_ne_zero (pow_ne_zero n' three_ne_zero)
    rcases n with _ | n <;> rcases n' with _ | n'
    · simp
    · simp
    · simp
    · rcases le_total n n' with l | l <;> simp [l]
  have e1 : 1 < ‖w e‖ := w0 ▸ w4 s1
  have r1 := abv_multiset_sum_induction na (R := (· < ‖w e‖)) (one_pos.trans e1) S (fun _ _ => lt_of_le_of_lt) fun x l => (wb _ _ (h x l).2.1).trans_lt (w4 ((top.2 x l).lt_of_ne fun o => s2 ⟨x, l, o⟩))
  have r2 := r1.le.trans a3
  by_cases rd : ResidueNotPthPower v L b
  · refine fun c m o => hasNormalForm_one_add_smul_of_Rd na vc z e1 (.trans ?_ T2) m rd (by simpa [← sub_sub] using abv_add_lt_of_lt_of_lt na (o.trans_lt e1) r1)
    exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) (norm_sub_one_pos_and_lt_one z).2.le pp.ne_zero) (a3.trans (by nlinarith)) (norm_nonneg _) (norm_nonneg _)
  have lo : ∀ k : ℕ, e / p ^ k ≤ e := fun k => div_le_self s1.le (one_le_pow₀ (by linarith))
  obtain _ | _ | n := n
  · exact (rd (a5 rfl)).elim
  · have nr : ∀ c, v (b - c) ≤ ‖ϖ‖ → normalFormCondition v L ζ (w e • c + (S.map fun x => w x.2.1 • x.2.2).sum) → normalFormCondition v L ζ (w e • b + (S.map fun x => w x.2.1 • x.2.2).sum) := fun c o g => normalFormCondition_of_abv_sub_le_one na g (by
      rw [add_sub_add_right_eq_sub, ← smul_sub, abv_smul_eq_norm_mul vc, ← inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), ← norm_inv, ← wϖ]
      exact mul_le_mul (w4.monotone (by simpa using a4)) o (v.nonneg _) (norm_nonneg _))
    by_cases! dp : ∃ k, ∃ c ∈ N, v c ≤ 1 ∧ v (b - c ^ p ^ k) < 1 ∧ ResidueNotPthPower v L c
    · obtain ⟨k, c, c1, c2, c3, c4⟩ := dp
      refine nr _ (ds _ (sub_mem a1 (pow_mem c1 _)) c3) (ro _ _ r2 (le c1) c2 k e s1.le a3 ?_)
      simpa using ih ((0, _, c) ::ₘ S) (by simp) (Multiset.forall_mem_cons.2 ⟨⟨c1, c2, (w4.monotone (lo k)).trans a3, (lo k).trans a4, fun _ => c4⟩, h⟩)
    have : ∀ k, ∃ c ∈ N, v c ≤ 1 ∧ v (b - c ^ p ^ k) < 1 := fun k => by
      induction k with
      | zero => exact ⟨b, a1, a2, by simp⟩
      | succ k i =>
        obtain ⟨c, c1, c2, c3⟩ := i
        obtain ⟨d, d1, d2, d3⟩ := rt c c1 c2 (dp k c c1 c2 c3)
        exact ⟨d, d1, d2, by simpa [pow_succ', pow_mul] using abv_add_lt_of_lt_of_lt na c3 ((abv_pow_sub_pow_le_abv_sub na c2 ((integralElementsSubring₂ na).pow_mem d2 p) (p ^ k)).trans_lt d3)⟩
    obtain ⟨c, c1, c2⟩ : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ v (b - algebraMap _ F c) ≤ ‖ϖ‖ := by
      rcases a2.lt_or_eq with l | l
      · exact ⟨0, by simp, by simpa using ds b a1 l⟩
      obtain ⟨c, o⟩ := cs b a2 fun k => (this k).imp fun c o => ⟨le o.1, o.2.2⟩
      obtain ⟨j, ω, j1, j2, j3⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near ((vc c).symm.trans ((abv_eq_of_abv_sub_lt₂ na (by rwa [l, v.map_sub])).trans l))
      have u : v (b - algebraMap _ F ω) < 1 := by simpa using abv_add_lt_of_lt_of_lt na o ((vc _).trans_lt j3)
      have u' := abv_sub_eq_abv_pow_sub_one na (n := j) (by rw [← map_natCast (algebraMap (Qb p) F), vc, AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one j1]) (by rw [← map_pow, j2, map_one]) u
      exact ⟨ω, by simpa [vc] using abv_sub_le_of_le_of_le na a2 u.le, u' ▸ ds _ (sub_mem (pow_mem a1 _) (one_mem _)) (u' ▸ u)⟩
    refine nr _ c2 ?_
    rw [Algebra.smul_def, ← map_mul, add_comm]
    exact normalFormCondition_add_algebraMap na vc z T1 T2 r2 (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) c1).trans a3) (ih S (by simp) h)
  obtain ⟨c, c1, c2, c3⟩ := rt b a1 a2 rd
  have d1 := sub_mem a1 (pow_mem c1 p)
  have d2 : v (ϖ⁻¹ • (b - c ^ p)) ≤ 1 := by rw [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 h0)]; exact ds _ d1 c3
  have d3 := (w4.monotone (sub_one_lt e).le).trans a3
  replace a4 : e ≤ n + 2 := by simpa [add_assoc, one_add_one_eq_two] using a4
  have := ro _ _ (abv_add_le_of_le_of_le na ((wb _ _ d2).trans d3) r2) (le c1) c2 1 e s1.le a3 (by
    simpa using ih ((n + 1, e / p ^ 1, c) ::ₘ (n + 1, e - 1, ϖ⁻¹ • (b - c ^ p)) ::ₘ S) (by simp [pow_succ _ (n + 1)]; have := Nat.pos_of_ne_zero (pow_ne_zero (n + 1) three_ne_zero); omega)
      (Multiset.forall_mem_cons.2 ⟨⟨c1, c2, (w4.monotone (lo 1)).trans a3, by
        rw [pow_one, div_le_iff₀ (by linarith), max_eq_left (by omega)]; push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)], nofun⟩,
      Multiset.forall_mem_cons.2 ⟨⟨by rw [Algebra.smul_def, map_inv₀]; exact mul_mem (inv_mem mϖ) d1, d2, d3, by rw [max_eq_left (by omega)]; push_cast; linarith, nofun⟩, h⟩⟩))
  rwa [← mul_smul, ← wϖ, ← w1, sub_add_cancel, ← add_assoc, ← smul_add, pow_one, add_sub_cancel] at this
end
theorem kummerNormalForm_of (s0 : S0) : KummerNormalForm := by
  intro p _ F _ _ v D L p2 na vc s ζ sm z f mf f0
  have pp : p.Prime := Fact.out
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨p0, p1⟩ := norm_sub_one_pos_and_lt_one z
  obtain ⟨o1, o2⟩ := s0 p F v D L p2 na vc s sm
  have vp : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) F)]
  have vp1 : v p < 1 := vp ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have od := pp.odd_of_ne_two p2
  have or : ∀ (b : Fin p → L) β, β ∈ L → v (∑ i, s ^ i.1 * (b i).1 ^ p - (b 0).1 ^ p) ≤ v (∑ i, s ^ i.1 * (b i).1 ^ p - (b 0).1 ^ p + β ^ p) := fun b β m => by
    have := o1 (Function.update b 0 ⟨β, m⟩) 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl fun i o => by rw [Function.update_of_ne (Finset.ne_of_mem_erase o)], Function.update_self, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.val_zero, pow_zero, one_mul, one_mul, add_comm, ← v.map_pow] at this
    simpa using abv_sub_le_of_le_of_le na le_rfl this
  have vl : ∀ a ∈ L, a ≠ 0 → ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c ^ p‖ := fun a m o => by
    obtain ⟨N, ϖ, -, a1, -, a2⟩ := sm.2.1 {⟨a, m⟩}
    obtain ⟨n, e⟩ := (a2 a (a1 _ (Finset.mem_singleton_self _))).1 o
    obtain ⟨c, k⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n) pp.pos
    rw [← norm_zpow, ← k] at e
    exact ⟨c, fun u => o (by simpa [u, pp.ne_zero] using e), e⟩
  obtain ⟨T, T1, T2⟩ : ∃ T : ℝ, 1 < T ∧ ‖ζ - 1‖ * T ^ 2 ≤ 1 := ⟨√‖ζ - 1‖⁻¹, Real.lt_sqrt_of_sq_lt (by simpa using (one_lt_inv₀ p0).2 p1), by rw [Real.sq_sqrt (by positivity), mul_inv_cancel₀ p0.ne']⟩
  have key : ∀ k, ∀ a ∈ L, v a ≤ T ^ p ^ k → ‖ζ - 1‖ ^ p * v a < 1 → ndN v L ζ (1 + (ζ - 1) ^ p • a) := fun k => by
    induction k with
    | zero =>
      intro a m t _
      rcases eq_or_ne a 0 with rfl | a0
      · exact hasNormalForm_one_add_smul m (by simp)
      obtain ⟨N, ϖ, le, a1, a2, a3, a4, a5⟩ : ∃ (N : Subfield F) (ϖ : Qb p), N ≤ L.toSubfield ∧ a ∈ N ∧ algebraMap _ F ϖ ∈ N ∧ ‖ϖ‖ ≤ 1 ∧ (∀ a ∈ N, a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧
          ∀ a ∈ N, v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1 := by
        obtain ⟨N, ϖ, le, a1, a2, a3⟩ := sm.2.1 {⟨a, m⟩}
        rcases le_total ‖ϖ‖ 1 with l | l
        · exact ⟨N, ϖ, le, a1 _ (Finset.mem_singleton_self _), a2, l, fun a m => (a3 a m).1, fun a m => (a3 a m).2⟩
        · exact ⟨N, ϖ⁻¹, le, a1 _ (Finset.mem_singleton_self _), map_inv₀ (algebraMap (Qb p) F) ϖ ▸ inv_mem a2, norm_inv ϖ ▸ inv_le_one_of_one_le₀ l,
            fun a m o => let ⟨n, e⟩ := (a3 a m).1 o; ⟨-n, by simp [e]⟩, fun a m => (a3 a m).2⟩
      have q0 : v p ≠ 0 := vp ▸ norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 pp.ne_zero)
      obtain ⟨j, hj⟩ := a4 p (natCast_mem _ _) (v.ne_zero_iff.1 q0)
      have h0 : ϖ ≠ 0 := by
        rintro rfl
        rw [norm_zero, zero_zpow_eq] at hj
        split_ifs at hj
        exacts [vp1.ne hj, q0 hj]
      have h1 : ‖ϖ‖ < 1 := a3.lt_of_ne fun e => vp1.ne (by rw [hj, e, one_zpow])
      have n0 := norm_pos_iff.2 h0
      obtain ⟨n, hn⟩ := a4 a a1 a0
      refine normalFormCondition_of_discrete_subfield na vc z T1 T2 le a2 h0 h1 (fun x m l => ?_) (fun b m l r => ?_) sm.2.2.1 (n := -n) (b := ϖ⁻¹ ^ n • a) (by simpa [← hn] using t)
        (by rw [Algebra.smul_def, map_zpow₀, map_inv₀]; exact mul_mem (zpow_mem (inv_mem a2) _) a1) (by simp [abv_smul_eq_norm_mul vc, hn, zpow_ne_zero, n0.ne']) a m (by simp [smul_smul, zpow_ne_zero, h0])
      · rcases eq_or_ne x 0 with rfl | o
        · simp
        obtain ⟨i, e⟩ := a4 x m o
        rw [e] at l ⊢
        simpa using zpow_le_zpow_right_of_le_one₀ n0 a3 (show 1 ≤ i from (zpow_lt_one_iff_right_of_lt_one₀ n0 h1).1 l)
      obtain ⟨β, β1, β2⟩ : ∃ β ∈ L, v (b - β ^ p) < 1 := by simpa [ResidueNotPthPower, l, show b ∈ L from le m] using r
      obtain ⟨c, e⟩ := a5 b m l
      have c1 : v (c 0) ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 ((o1 (fun i => ⟨c i, le (c i).2⟩) 0).trans (by simpa using abv_sub_le_of_le_of_le na l e.le))
      have β3 : v (-β) ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by simpa using abv_sub_le_of_le_of_le na l β2.le)
      refine ⟨c 0, (c 0).2, c1, ?_⟩
      have := abv_add_lt_of_lt_of_lt na e ((or (fun i => ⟨c i, le (c i).2⟩) _ (add_mem (le (c 0).2) (neg_mem β1))).trans_lt ?_)
      · simpa using this
      refine (congrArg v ?_).trans_lt (abv_add_lt_of_lt_of_lt na (abv_sub_lt_of_lt_of_lt na β2 e) ((abv_add_pow_sub_pow_sub_pow_le_abv_prime na pp c1 β3).trans_lt vp1))
      rw [od.neg_pow]; ring
    | succ k ih =>
      intro a m t l
      rcases le_or_gt (v a) 1 with u | u
      · exact hasNormalForm_one_add_smul m u
      obtain ⟨c, -, hc⟩ := vl a m (v.pos_iff.1 (one_pos.trans u))
      rw [norm_pow] at hc
      have c1 : 1 < ‖c‖ := (one_lt_pow_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 (hc ▸ u)
      have c2 : ‖ζ - 1‖ * ‖c‖ < 1 := (pow_lt_one_iff_of_nonneg (by positivity) pp.ne_zero).1 (by rwa [mul_pow, ← hc])
      obtain ⟨b, hb⟩ := (o2 a m).1
      have b0 : v (∑ i, s ^ i.1 * (b i).1 ^ p) ≤ v a := by simpa using abv_sub_le_of_le_of_le na le_rfl (hb.trans (mul_le_of_le_one_right (v.nonneg _) vp1.le))
      have b1 : v (b 0) ≤ ‖c‖ := (pow_le_pow_iff_left₀ (v.nonneg _) (norm_nonneg _) pp.ne_zero).1 (hc ▸ (o1 b 0).trans b0)
      replace hb : v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ ‖c‖ := hb.trans (le_of_mul_le_mul_left (by
        obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
        have := congrArg v k1
        rw [abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc, k2, mul_one, norm_pow] at this
        rw [mul_left_comm, this, hc, ← mul_pow, mul_comm]
        exact pow_le_of_le_one (by positivity) c2.le pp.ne_zero) p0)
      obtain ⟨a', m', e, g, a1, a2, a3, a4, -⟩ := exists_normalForm_division_step na vc z m (b 0).2 ((mul_le_mul_of_nonneg_left b1 p0.le).trans_lt c2)
      have or := or b
      have mρ : ∑ i, s ^ i.1 * (b i).1 ^ p - (b 0).1 ^ p ∈ L := sub_mem (sum_mem fun i _ => mul_mem (pow_mem sm.1.1 _) (pow_mem (b i).2 _)) (pow_mem (b 0).2 _)
      have ρ1 := abv_sub_le_of_le_of_le na b0 (v.map_pow _ _ ▸ (o1 b 0).trans b0)
      have ρ2 : v (a - (b 0).1 ^ p - e - (∑ i, s ^ i.1 * (b i).1 ^ p - (b 0).1 ^ p)) ≤ ‖c‖ := by convert abv_sub_le_of_le_of_le na hb (a4.trans b1) using 2; ring
      generalize ∑ i, s ^ i.1 * (b i).1 ^ p - (b 0).1 ^ p = ρ at *
      refine g ((le_or_gt (v ρ) ‖c‖).elim (fun o => ?_) fun o => ?_)
      · have : v a' ≤ ‖c‖ := by simpa [a1] using abv_add_le_of_le_of_le na ρ2 o
        exact ih a' m' (this.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) pp.ne_zero).1 (by rwa [← hc, ← pow_mul, ← pow_succ])))
          ((mul_le_mul (pow_le_of_le_one p0.le p1.le pp.ne_zero) this (v.nonneg _) p0.le).trans_lt c2)
      have ρ0 := one_pos.trans (c1.trans o)
      obtain ⟨d, d0, hd⟩ := vl ρ mρ (v.pos_iff.1 ρ0)
      replace d0 := pow_ne_zero p d0
      refine hasNormalForm_one_add_smul_of_Rd na vc z (c := d ^ p) (b := (d ^ p)⁻¹ • ρ) (hd ▸ c1.trans o) (hd ▸ (mul_le_mul_of_nonneg_left ρ1 (by positivity)).trans l.le) m' ⟨L.smul_mem mρ, ?_, fun β mβ => ?_⟩ ?_
      · rw [abv_smul_eq_norm_mul vc, norm_inv, ← hd, inv_mul_cancel₀ ρ0.ne']
      · have := or _ (neg_mem (L.smul_mem (x := d) mβ))
        rwa [← inv_smul_smul₀ d0 (β ^ p), ← smul_sub, abv_smul_eq_norm_mul vc, norm_inv, ← hd, one_le_inv_mul₀ ρ0, sub_eq_add_neg, ← smul_pow, ← od.neg_pow]
      rw [smul_inv_smul₀ d0, ← hd]
      rw [a1, abv_eq_of_abv_sub_lt₂ na (ρ2.trans_lt o)] at a2
      simpa using abv_add_lt_of_lt_of_lt na (a2.trans_lt (mul_lt_of_lt_one_left ρ0 a3)) (ρ2.trans_lt o)
  obtain ⟨c, c0, hc⟩ := vl f mf f0
  obtain ⟨u, mu, rfl⟩ : ∃ u ∈ L, f = algebraMap _ F c ^ p * u := ⟨_, div_mem mf (pow_mem (L.algebraMap_mem c) _), (mul_div_cancel₀ _ (by simpa using fun o => (c0 o).elim)).symm⟩
  refine hasNormalForm_pow_mul (L.algebraMap_mem c) ?_
  have u1 : v u = 1 := by simpa [vc, c0] using hc
  have u2 := abv_sub_le_of_le_of_le na u1.le v.map_one.le
  have m1 := sub_mem mu (one_mem L)
  by_cases rd : ResidueNotPthPower v L (u - 1)
  · exact ⟨1, one_mem _, _, m1, 1, by simp, u2, .inr ⟨by simpa using p1, by simp, rd⟩⟩
  obtain ⟨β, β1, β2⟩ : ∃ β ∈ L, v (u - 1 - β ^ p) < 1 := by simpa [ResidueNotPthPower, u2, m1] using rd
  have β3 : v β ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by simpa using abv_sub_le_of_le_of_le na u2 β2.le)
  have g1 : v ((1 + β) ^ p - u) < 1 := by convert abv_sub_lt_of_lt_of_lt na ((abv_add_pow_sub_pow_sub_pow_le_abv_prime na pp v.map_one.le β3).trans_lt vp1) β2 using 2; ring
  have g2 := (abv_eq_of_abv_sub_lt₂ na (u1 ▸ g1)).trans u1
  have g0 : (1 + β) ^ p ≠ 0 := v.ne_zero_iff.1 (g2 ▸ one_ne_zero)
  have mg := add_mem (one_mem L) β1
  have l0 := pow_ne_zero p (norm_pos_iff.1 p0)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (v (((ζ - 1) ^ p)⁻¹ • (u / (1 + β) ^ p - 1))) T1
  have := hasNormalForm_pow_mul mg (key k _ (L.smul_mem (sub_mem (div_mem mu (pow_mem mg p)) (one_mem _))) (hk.le.trans (pow_le_pow_right₀ T1.le (Nat.lt_pow_self pp.one_lt).le)) (by
    rwa [← norm_pow, ← abv_smul_eq_norm_mul vc, smul_inv_smul₀ l0, div_sub_one g0, map_div₀, g2, div_one, v.map_sub]))
  rwa [smul_inv_smul₀ l0, add_sub_cancel, mul_div_cancel₀ _ g0] at this
end ProPGrothendieck.CurveTowers.F
