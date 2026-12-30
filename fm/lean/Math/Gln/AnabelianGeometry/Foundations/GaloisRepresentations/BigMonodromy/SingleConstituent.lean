import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.RootsOfUnity
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.SingleConstituent
open ComplexPowerSumRoots FrobeniusMeanData MonodromyRankBound MonodromyRootsOfUnity
theorem null {x : ℂ} (hx : ‖x‖ ≤ 1) {e : ℕ → ℂ} (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun n => x ^ n * e n) atTop (𝓝 0) :=
  squeeze_zero_norm (a := fun n => ‖e n‖) (fun n => by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)) (by simpa using he.norm)
theorem top {a b : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ^ 2 ≤ r) (hb : ‖b‖ ^ 2 ≤ r) : ‖a * star b / r‖ ≤ 1 ∧ (‖a * star b / r‖ = 1 → ‖a‖ ^ 2 = r ∧ ‖b‖ ^ 2 = r) := by
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr, div_eq_one_iff_eq hr.ne']
  refine ⟨by nlinarith [sq_nonneg (‖a‖ - ‖b‖)], fun h => ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
theorem self {a : ℂ} {r : ℝ} (ha : ‖a‖ ^ 2 = r) : a * star a = r := by
  rw [← ha]; exact (Complex.mul_conj' a).trans (by simp)
variable {E : Type} [NormedField E] [IsAlgClosed E] {G : Type} [Group G] [TopologicalSpace G] {T : FrobeniusMeanData₂ E G}
  {I : Type} {d : I → ℕ} {Φ : (t : I) → G →* Matrix (Fin (d t)) (Fin (d t)) E}
omit [IsAlgClosed E] in
theorem exists_single_dominant_constituent (hT : ContinuityAndFrobeniusDensity T) (hM : T.MeanEqIntertwinerTrace) (hΦ : ∀ t, T.Good (Φ t) ∧ SpansMatrixAlgebra (Φ t)) (S : Finset I) (m : I → ℤ) (γ : I → E) (hγ : ∀ t, γ t ≠ 0) (hm : ∀ t ∈ S, m t ≠ 0)
    (hi : ∀ t ∈ S, ∀ t' ∈ S, (∀ n g, HasFrobeniusDegree₄ T n g → γ t ^ n * (Φ t g).trace = γ t' ^ n * (Φ t' g).trace) → t = t') {q : ℝ} (hq : 0 < q) {c : ℕ} (hc : 1 ≤ c)
    (h : Tendsto (fun n => T.av n ((∑ t ∈ S, (m t * T.io (γ t) ^ n) • T.ch (Φ t)) * star (∑ t ∈ S, (m t * T.io (γ t) ^ n) • T.ch (Φ t))) / (q : ℂ) ^ n - if c ∣ n then (c : ℂ) else 0) atTop (𝓝 0)) :
    ∃ t ∈ S, m t * m t = 1 ∧ ‖T.io (γ t)‖ ^ 2 = q ∧ (∀ t' ∈ S, t' ≠ t → ‖T.io (γ t')‖ ^ 2 < q) ∧
      ∃ ζ : E, IsPrimitiveRoot ζ c ∧ ∃ X ∈ SubgroupIntertwiners T.N (Φ t) (Φ t), X ≠ 0 ∧ Φ t T.F * X = ζ • (X * Φ t T.F) := by
  obtain ⟨R, ζ, hζ, r1, r2, r3, r4⟩ := roots hc
  choose A a1 a2 a3 a4 using fun x : I × I => hM _ _ (Φ x.2) (Φ x.1) (hΦ _).1 (hΦ _).1
  obtain ⟨r, hr, hr'⟩ := Finset.exists_max_image (insert q (S.image fun t => ‖T.io (γ t)‖ ^ 2)) id (by simp)
  have hqr : q ≤ r := hr' q (by simp)
  have hle : ∀ t ∈ S, ‖T.io (γ t)‖ ^ 2 ≤ r := fun t ht => hr' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
  have hr0 := hq.trans_le hqr
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr'' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hn : ‖(q : ℂ) / r‖ = q / r := by rw [norm_div]; simp [abs_of_pos, hq, hr0]
  let x : I × I → ℂ := fun t => T.io (γ t.1) * star (T.io (γ t.2)) / r
  let B : I × I → Multiset ℂ := fun t => ((A t).map T.io).map (x t * ·)
  have key : ∀ y : ℂ, ‖y‖ = 1 → ∑ t ∈ S ×ˢ S, m t.1 * m t.2 * ((B t).count y : ℤ) = (R.map ((q : ℂ) / r * ·)).count y := by
    intro y hy
    have := coef (Finset.insertNone (S ×ˢ S)) (fun o => o.elim (-1) fun t => m t.1 * m t.2) (fun o => o.elim (R.map ((q : ℂ) / r * ·)) B) (by
      have := (null (x := (q : ℂ) / r) (by rw [hn]; exact (div_le_one hr0).2 hqr) h).sub (tendsto_finsetSum (S ×ˢ S) fun t ht =>
        (null (top hr0 (hle _ (Finset.mem_product.1 ht).1) (hle _ (Finset.mem_product.1 ht).2)).1 (a4 t)).const_mul ((m t.1 : ℂ) * m t.2))
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at this
      refine this.congr fun n => ?_
      rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      simp only [Finset.sum_insertNone, Option.elim, B, powerSum_map_mul_left, r4, map_sum, star_smul, smul_mul_smul_comm, map_smul,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, x]
      have : ∀ a b c e : ℂ, a = c → a - b - (c - e) = -1 * b + e := by intro a b c e h; rw [h]; ring
      refine this _ _ _ _ (Finset.sum_congr rfl fun t _ => ?_)
      simp only [star_mul', star_pow, star_intCast, div_pow, mul_pow]; field_simp) y hy.ge
    simp only [Finset.sum_insertNone, Option.elim, neg_mul, one_mul, neg_add_eq_zero] at this
    exact_mod_cast this.symm
  have mem : ∀ y : ℂ, ‖y‖ = 1 → ∀ t ∈ S ×ˢ S, y ∈ B t → ‖T.io (γ t.1)‖ ^ 2 = r ∧ ‖T.io (γ t.2)‖ ^ 2 = r ∧ ∃ μ ∈ A t, T.io (γ t.1 * μ) = y * T.io (γ t.2) := by
    intro y hy t ht hB
    simp only [B, Multiset.map_map, Multiset.mem_map, Function.comp] at hB
    obtain ⟨μ, hμ, rfl⟩ := hB
    rw [norm_mul, a2 t μ hμ, mul_one] at hy
    obtain ⟨h1, h2⟩ := (top hr0 (hle _ (Finset.mem_product.1 ht).1) (hle _ (Finset.mem_product.1 ht).2)).2 hy
    refine ⟨h1, h2, μ, hμ, ?_⟩
    have := self h2
    simp only [x, map_mul]; field_simp; linear_combination (-(T.io (γ t.1) * T.io μ)) * this
  have k1 : ∑ t ∈ S, m t * m t * ((B (t, t)).count 1 : ℤ) = (R.map ((q : ℂ) / r * ·)).count 1 := by
    rw [← key 1 norm_one, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => (Finset.sum_eq_single_of_mem (f := fun y => m t * m y * ((B (t, y)).count 1 : ℤ)) t ht fun t' ht' hne => ?_).symm
    rw [Multiset.count_eq_zero.2 fun hB => hne ?_]; · simp
    obtain ⟨-, -, μ, hμ, e⟩ := mem 1 norm_one (t, t') (Finset.mem_product.2 ⟨ht, ht'⟩) hB
    have e' : γ t * μ = γ t' := T.io.injective (by simpa using e)
    obtain ⟨X, x1, x2, x3⟩ := (a3 _ μ).1 hμ
    refine (hi t ht t' ht' fun n g hg => ?_).symm
    rw [tr_eq hT (hΦ t').1 (hΦ t').2 (hΦ t).1 (hΦ t).2 x1 x2 (right_ne_zero_of_mul (e' ▸ hγ t')) x3 hg, ← e', mul_pow, mul_assoc]
  have nn : ∀ t ∈ S, 0 ≤ m t * m t * ((B (t, t)).count 1 : ℤ) := fun t _ => mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  have ge : ∀ t ∈ S, ‖T.io (γ t)‖ ^ 2 = r → 1 ≤ m t * m t * ((B (t, t)).count 1 : ℤ) := by
    intro t ht e
    have := (hΦ t).2.1
    have : 1 ∈ B (t, t) := Multiset.mem_map.2 ⟨T.io 1, Multiset.mem_map_of_mem _ ((a3 _ 1).2 ⟨1, fun h _ => by simp, one_ne_zero, by simp⟩), by simp only [x, self e]; simp [hr'']⟩
    exact mul_pos (mul_self_pos.2 (hm t ht)) (by exact_mod_cast Multiset.count_pos.2 this)
  obtain rfl : q = r := by
    by_contra hne
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 ((Finset.mem_insert.1 hr).resolve_left (Ne.symm hne))
    have h1 := (ge t ht e).trans (Finset.single_le_sum nn ht)
    rw [k1, Multiset.count_eq_zero.2] at h1
    · simp at h1
    · intro h2
      obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h2
      have := congrArg norm e
      rw [norm_mul, r3 a ha, hn, mul_one, norm_one, div_eq_one_iff_eq hr0.ne'] at this
      exact hne this
  simp only [div_self hq', one_mul, Multiset.map_id'] at key k1
  rw [r1] at k1
  obtain ⟨t, ht, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (k1.trans_ne (by simp))
  have t1 := (mem 1 norm_one (t, t) (Finset.mem_product.2 ⟨ht, ht⟩) (Multiset.count_ne_zero.1 fun e => h0 (by simp [e]))).1
  rw [← Finset.add_sum_erase _ _ ht] at k1
  have nn' := fun t' (h : t' ∈ S.erase t) => nn t' (Finset.mem_of_mem_erase h)
  have g1 := ge t ht t1
  have g2 := Finset.sum_nonneg nn'
  have uniq : ∀ t' ∈ S, ‖T.io (γ t')‖ ^ 2 = q → t' = t := fun t' ht' e => by
    by_contra hne
    have := (ge t' ht' e).trans (Finset.single_le_sum nn' (Finset.mem_erase.2 ⟨hne, ht'⟩))
    omega
  refine ⟨t, ht, Int.eq_one_of_mul_eq_one_right (mul_self_nonneg _) (b := (B (t, t)).count 1) (by omega), t1, fun t' ht' hne => lt_of_le_of_ne (hle t' ht') fun e => hne (uniq t' ht' e), ?_⟩
  have hz := hζ.norm'_eq_one (by omega)
  obtain ⟨⟨u, u'⟩, hu, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((key ζ hz).trans_ne (by simp [r2]))
  obtain ⟨u1, u2, μ, hμ, e⟩ := mem ζ hz _ hu (Multiset.count_ne_zero.1 fun e => h0 (by simp [e]))
  obtain rfl := uniq u (Finset.mem_product.1 hu).1 u1
  obtain rfl := uniq u' (Finset.mem_product.1 hu).2 u2
  rw [map_mul, mul_comm] at e
  have e' := mul_right_cancel₀ ((map_ne_zero T.io).2 (hγ _)) e
  exact ⟨μ, IsPrimitiveRoot.of_map_of_injective (f := T.io) (e' ▸ hζ) T.io.injective, (a3 _ μ).1 hμ⟩

theorem point {ι : Type} (S : Finset ι) (m : ι → ℂ) (A : ι → Multiset ℂ) (A₀ B : Multiset ℂ) (ε : ℤ) (hε : ε * ε = 1) (hA : ∀ t ∈ S, ∀ a ∈ A t, ‖a‖ < 1) (h0 : A₀ ≠ 0) (h1 : ∀ a ∈ A₀, ‖a‖ = 1)
    (hB : 0 ∉ B) (h : ∀ n, 1 ≤ n → ε * psm A₀ n + ∑ t ∈ S, m t * psm (A t) n = - psm B n) (h' : ∀ n, 1 ≤ n → ‖psm (B.map (·⁻¹)) n‖ = ‖psm B n‖) : B = A₀ := by
  have hb : ∀ b ∈ B, 1 ≤ ‖b‖ := fun b hb => by
    have := bd (B.map (·⁻¹)) (‖(ε : ℂ)‖ * A₀.card + ∑ t ∈ S, ‖m t‖ * (A t).card) 1 zero_le_one (fun n hn => by
      rw [h' n hn, ← norm_neg, ← h n hn, one_pow, mul_one]
      refine norm_add_le_of_le ?_ (norm_sum_le_of_le _ fun t ht => ?_) <;> rw [norm_mul]
      · exact mul_le_mul_of_nonneg_left (norm_powerSum_le_card _ (fun a ha => (h1 a ha).le) n) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (norm_powerSum_le_card _ (fun a ha => (hA t ht a ha).le) n) (norm_nonneg _)) b⁻¹ (Multiset.mem_map_of_mem _ hb)
    rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 fun e => hB (e ▸ hb))] at this
  have hl : Tendsto (fun n => psm B n + ε * psm A₀ n) atTop (𝓝 0) := by
    have := (tendsto_finsetSum S fun t ht => (tendsto_multiset_sum (A t) fun a ha => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hA t ht a ha)).const_mul (m t)).neg
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_zero, mul_zero, Finset.sum_const_zero, neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := h n hn
    simp only [psm] at this ⊢
    linear_combination -this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
  · have := eq_of (B + A₀) 0 (fun a ha => (Multiset.mem_add.1 ha).elim (hb a) fun h => (h1 a h).ge) (by simp) (by simpa [psm] using hl)
    exact (h0 (add_eq_zero.1 this).2).elim
  · exact eq_of _ _ hb (fun a ha => (h1 a ha).ge) (by simpa [sub_eq_add_neg] using hl)

theorem single [IsTopologicalGroup G] [T.N.Normal] [Fintype I] (hT : ContinuityAndFrobeniusDensity T) (hM : T.MeanEqIntertwinerTrace) (hav : ∀ n f f', (∀ g, HasFrobeniusDegree₄ T n g → f g = f' g) → T.av n f = T.av n f')
    (hΦ : ∀ t, T.Good (Φ t) ∧ SpansMatrixAlgebra (Φ t)) (m : I → ℤ) (γ : I → E) (hγ : ∀ t, γ t ≠ 0) {q : ℕ} (hq : 0 < q) {c : ℕ} (hc : 1 ≤ c) (s : ℕ → G → E)
    (hs : ∀ n g, s n g = ∑ t, m t * γ t ^ n * (Φ t g).trace)
    (h : Tendsto (fun n => T.av n (fun g => T.io (s n g) * star (T.io (s n g))) / (q : ℂ) ^ n - if c ∣ n then (c : ℂ) else 0) atTop (𝓝 0)) :
    ∃ t J, ‖T.io (γ t)‖ ^ 2 = q ∧ J ^ c = 1 ∧ T.N ≤ CommutingStabilizer (Φ t) J ∧ IsOpen (CommutingStabilizer (Φ t) J : Set G) ∧ (∃ ζ, IsPrimitiveRoot ζ c ∧ CommutesUpToScalar (Φ t) J T.F ζ) ∧
      ∀ n g, 1 ≤ n → HasFrobeniusDegree₄ T n g → g ∈ T.Fr → ∀ B : Multiset E, 0 ∉ B → (∀ k, 1 ≤ k → s (n * k) (g ^ k) = - psm B k ∧ ‖T.io (psm (B.map ((q : E) ^ n / ·)) k)‖ = ‖T.io (psm B k)‖) →
        s n g = - (γ t ^ n * (Φ t g).trace) := by
  obtain ⟨S, m', s1, s2, s3⟩ := merge m fun t (x : {x : ℕ × G // HasFrobeniusDegree₄ T x.1 x.2}) => γ t ^ x.1.1 * (Φ t x.1.2).trace
  have s4 : ∀ n g, HasFrobeniusDegree₄ T n g → T.io (s n g) = ∑ t ∈ S, m' t * T.io (γ t) ^ n * T.ch (Φ t) g := fun n g hg => by
    have := congrFun s3 ⟨(n, g), hg⟩
    simp only [Finset.sum_apply, Pi.smul_apply] at this
    simp only [zsmul_eq_mul, ← mul_assoc] at this
    rw [hs, this]; simp [FrobeniusMeanData₂.ch]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨t, ht, t1, t2, t3, ζ, hζ, X, x1, x2, x3⟩ := exists_single_dominant_constituent hT hM hΦ S m' γ hγ s2 (fun t ht t' ht' e => s1 ht ht' (funext fun x => e _ _ x.2)) hq' hc
    (h.congr fun n => by
      rw [hav n _ _ fun g hg => ?_]; · rfl
      simp only [s4 n g hg, Pi.mul_apply, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])
  obtain ⟨J, j1, j2, j3, j4⟩ := exJ hT (hΦ t).1 (hΦ t).2 hc hζ.pow_eq_one x1 x2 x3
  refine ⟨t, J, t2, j1, j2, j3, ⟨ζ, hζ, j4⟩, fun n g hn hg hf B hB hk => ?_⟩
  set a := T.io (γ t) with ha
  have a0 : a ≠ 0 := (map_ne_zero _).2 (hγ t)
  have := point (S.erase t) (fun t => m' t) (fun t' => (rt T.io (Φ t' g)).map ((T.io (γ t') / a) ^ n * ·)) (rt T.io (Φ t g)) ((B.map T.io).map ((a ^ n)⁻¹ * ·)) (m' t) t1
    (fun t' ht' x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      rw [norm_mul, (hΦ t').1.2 g hf y hy, mul_one, norm_pow, norm_div]
      refine pow_lt_one₀ (by positivity) ((div_lt_one (norm_pos_iff.2 a0)).2 (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)) (by omega)
      rw [t2]; exact t3 _ (Finset.mem_erase.1 ht').2 (Finset.mem_erase.1 ht').1)
    (by have := (hΦ t).2.1; rw [← Multiset.card_pos, card_complexEigenvalues]; exact Fintype.card_pos) ((hΦ t).1.2 g hf) (by simpa [a0] using hB)
    (fun k hk' => by
      have := s4 _ _ (hg.pow k)
      rw [(hk k hk').1, ← Finset.add_sum_erase _ _ ht, map_neg] at this
      rw [powerSum_map_mul_left, powerSum_map_ringHom, ← mul_neg, this, mul_add, Finset.mul_sum]
      simp only [powerSum_map_mul_left, powerSum_roots_eq_trace_pow _ _ hk', FrobeniusMeanData₂.ch, map_pow, ← ha, pow_mul, div_pow, inv_pow]
      congr 1
      · field_simp
      · exact Finset.sum_congr rfl fun _ _ => by field_simp)
    (fun k hk' => by
      have e : ((B.map T.io).map ((a ^ n)⁻¹ * ·)).map (·⁻¹) = ((B.map ((q : E) ^ n / ·)).map T.io).map (((star a) ^ n)⁻¹ * ·) := by
        simp only [Multiset.map_map]
        refine Multiset.map_congr rfl fun b _ => ?_
        have h1 : (q : ℂ) = a * star a := by rw [self t2]; simp
        have h2 : star a ≠ 0 := by simpa using a0
        simp only [Function.comp, map_div₀, map_pow, map_natCast, h1, mul_pow]; field_simp
      rw [e, powerSum_map_mul_left, powerSum_map_mul_left, powerSum_map_ringHom, powerSum_map_ringHom, norm_mul, norm_mul, (hk k hk').2]; simp)
  have e := congrArg (psm · 1) this
  simp only [powerSum_map_mul_left, powerSum_map_ringHom, powerSum_roots_eq_trace_pow _ _ le_rfl, pow_one] at e
  have e2 := (hk 1 le_rfl).1
  rw [mul_one, pow_one] at e2
  rw [e2, neg_inj]
  apply T.io.injective
  rw [map_mul, map_pow, ← e, ← ha]; field_simp
end PadicSections.G.FunctionFieldLanglands.SingleConstituent
