import Gln.GaussianModel.AllRanks.Growth.Entropy
import Gln.GaussianModel.AllRanks.Growth.ProductKernel

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Real _root_.Grand.Count

variable {K M Ω : Lin} [Tensor K] [World M] [Tensor Ω] {J : Type} {X X' : Sys M} {ν ν' ε R a h s s' : ℝ}

theorem corank_finsetInf {α : Type*} (S : Finset α) (C : α → K.Sub Unit) : 1 - rk (S.inf C) ≤ ∑ b ∈ S, (1 - rk (C b)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S n h => rw [inf_cons, sum_cons]; linarith [rk_sup_add_inf (C a) (S.inf C), rk_le_one (C a ⊔ S.inf C)]

structure Windows (V : ℕ → M.Div) (h : ℝ) : Prop where
  pos : 0 < h
  nonneg (b) : 0 ≤ V b
  le (b) : h ≤ ddeg (V b)
  disjoint : Pairwise fun b c => V b ⊓ V c = 0

theorem Windows.excess_le_of_zeros_gt_poles {V : ℕ → M.Div} (v : Windows V h) {C A : M.Sub Unit} (n : Neutral C) (b : Bdl A) {l : ℕ} (p : 0 < l) (tall : ht A ≤ l * h * a)
    (small : ∀ c < l, exc (red (V c) C) (red (V c) A) ≤ ε) : exc C A ≤ ε + a := by
  have key := sum_loss_le (S := range l) (fun c _ => v.nonneg c) (v.disjoint.set_pairwise _) n.1 b
  have : ∑ _ ∈ range l, h * (exc C A - ε) ≤ ∑ c ∈ range l, ddeg (V c) * (red (V c)).loss C A := sum_le_sum fun c m =>
    (mul_le_mul_of_nonneg_left (by rw [Spec.loss_eq_exc_sub_exc]; linarith [small c (mem_range.1 m)]) v.pos.le).trans
      (mul_le_mul_of_nonneg_right (v.le c) (Spec.loss_nonneg ..))
  rw [sum_const, card_range, nsmul_eq_mul] at this
  exact le_of_mul_le_mul_left (a := l * h) (by linarith [n.2]) (by have := v.pos; positivity)

variable (e : J → SitedFieldEmbedding K M) (V : J → M.Div)

def RelAt (X : Sys M) (ν ε : ℝ) : Prop :=
  ∃ A C, sys ⊤ A = X ∧ 1 - rk C ≤ ν * (1 - rk A) ∧ ∀ j, exc (red (V j) (e j C)) (red (V j) A) ≤ ε * (1 - rk A)

def ChainAt (X : Sys M) (ν R a : ℝ) : Prop := ∃ (A : _) (C : ℕ → K.Sub Unit), sys ⊤ A = X ∧ C 0 = ⊤ ∧ Antitone C ∧
  (∀ t, 1 - rk (C t) ≤ ν * R ^ t * (1 - rk A)) ∧ ∀ j T, ∑ t ∈ range T, exc (red (V j) (e j (C (t + 1)))) (red (V j) A) ≤ a * (1 - rk A)

variable {e V}

theorem excess_red_perm {V : M.Div} (p : PosDiv V) (g) (A B : M.Sub Unit) : exc (red V (perm g A)) (red V (perm g B)) = exc (red V A) (red V B) := by
  have := distAt_perm g V A B
  simp only [distAt_eq p, dist_eq_two_mul_excess, Spec.rk_eq, Emb.rk_eq] at this; linarith

theorem ChainAt.one (o : 1 ≤ R) : ChainAt e V 1 1 R 0 :=
  ⟨⊥, fun t => if t = 0 then ⊤ else ⊥, rfl, rfl, antitone_nat_of_succ_le (by simp),
    fun t => by simpa using (one_le_pow₀ o).trans (le_add_of_nonneg_right (rk_nonneg _)), by simp⟩

variable (n : ∀ j (C : K.Sub Unit), Neutral (e j C))
include n

theorem ChainAt.mul (p : ∀ j, PosDiv (V j)) (x : ChainAt e V X ν R a) (y : RelAt e V X' ν' ε) (big : 1 ≤ R * X'.rank) :
    ChainAt e V (X * X') (ν * (ν' + 1)) R (a + ε) := by
  obtain ⟨A, C, rfl, top, anti, co, sh⟩ := x
  obtain ⟨S, c, oA, oC⟩ := Site.exists_large ((eventually_on A).and (eventually_countable_forall.2 fun t => eventually_on (C t)))
  obtain ⟨A', D, rfl, oA', oD, co', sh'⟩ : ∃ A' D, sys ⊤ A' = X' ∧ On Sᶜ A' ∧ On Sᶜ D ∧ 1 - rk D ≤ ν' * (1 - rk A') ∧
      ∀ j, exc (red (V j) (e j D)) (red (V j) A') ≤ ε * (1 - rk A') := by
    obtain ⟨A', D, rfl, co, sh⟩ := y
    obtain ⟨T, t, o, o'⟩ := Site.exists_large ((eventually_on A').and (eventually_on D))
    obtain ⟨g, d⟩ := Site.exists_disjoint t c
    exact ⟨perm g A', perm g D, by simpa using sys_perm g ⊤ A', On.compl (On.image o g) d, On.compl (On.image o' g) d, by simpa using co,
      fun j => by simpa [(e j).map_perm, excess_red_perm (p j)] using sh j⟩
  have i : Indep A A' := ⟨S, oA, oA'⟩
  rw [Sys.rank_sys, excess_top_eq_one_sub_rk] at big
  refine ⟨A ⊔ A', fun t => C t ⊔ C (t - 1) ⊓ D, by rw [sys_mul (by simp) oA (by simp) oA', top_inf_eq], by simp [top],
    fun s t l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by omega))), fun t => ?_, fun j T => ?_⟩ <;> rw [i.rk_sup, sub_sub_cancel]
  · obtain _ | t := t
    · have := mul_nonneg ((sub_nonneg.2 (rk_le_one _)).trans (co 0)) (add_nonneg ((sub_nonneg.2 (rk_le_one _)).trans co') (sub_nonneg.2 (rk_le_one A')))
      simp only [top, top_sup_eq, rk_top, Nat.card_unique]; push_cast; linarith
    have b := rk_sup_add_inf (C (t + 1)) (C t ⊓ D)
    rw [← inf_assoc, inf_of_le_left (anti t.le_succ), Indep.rk_inf ⟨S, oC _, oD⟩, Indep.rk_inf ⟨S, oC _, oD⟩] at b
    have z (t) := (sub_nonneg.2 (rk_le_one _)).trans (co t)
    have u := mul_le_mul (co (t + 1)) co' (sub_nonneg.2 (rk_le_one _)) (z _)
    have v := mul_le_mul (co t) ((rk_le_one D).trans big) (rk_nonneg _) (z _)
    simp only [Nat.add_sub_cancel, pow_succ] at u ⊢; linarith
  let f (Z : K.Sub Unit) := exc (red (V j) (e j Z)) (red (V j) (A ⊔ A'))
  have sub (Y Z) : f (Y ⊔ Z) + f (Y ⊓ Z) ≤ f Y + f Z := by
    simpa [f, red_sup (n j Y) (n j Z), red_inf (n j Y) (n j Z)] using
      Hulls.excess_submodular₄ (red (V j) (e j Y)) (red (V j) (A ⊔ A')) (red (V j) (e j Z)) (red (V j) (A ⊔ A'))
  have sort : ∑ t ∈ range T, f (C (t + 1) ⊔ C t ⊓ D) + f (C T ⊓ D) ≤ ∑ t ∈ range T, f (C (t + 1)) + f D := by
    induction T with
    | zero => simp [top]
    | succ T ih =>
      have := sub (C (T + 1)) (C T ⊓ D)
      rw [← inf_assoc, inf_of_le_left (anti T.le_succ)] at this
      simp only [sum_range_succ]; linarith
  have left (t) : f (C t) = _ := rankExcess_red_sup (V j) ⟨S, (e j).on (oC t), oA'⟩ i
  have right := rankExcess_red_sup (V j) (Indep.symm ⟨S, oA, (e j).on oD⟩) i.symm
  rw [sup_comm] at right
  simp only [left, ← mul_sum] at sort
  change ∑ t ∈ range T, f (C (t + 1) ⊔ C t ⊓ D) ≤ _
  linarith [show 0 ≤ f (C T ⊓ D) from exc_nonneg .., mul_le_mul_of_nonneg_left (sh j T) (sub_nonneg.2 (rk_le_one A')),
    mul_le_mul_of_nonneg_left (sh' j) (sub_nonneg.2 (rk_le_one A))]

theorem RelAt.prod (p : ∀ j, PosDiv (V j)) {X : ℕ → Sys M} (x : ∀ i, RelAt e V (X i) ν ε) (o : 1 ≤ R) (big : ∀ i, 1 ≤ R * (X i).rank) (l : ℕ) {t : ℕ}
    (pos : 0 < t) : RelAt e V (∏ i ∈ range l, X i) ((ν + 1) ^ l * R ^ t) (l * ε / t) := by
  obtain ⟨A, C, eq, -, anti, co, sh⟩ : ChainAt e V (∏ i ∈ range l, X i) ((ν + 1) ^ l) R (l * ε) := by
    induction l with
    | zero => simpa using .one o
    | succ l ih => simpa only [prod_range_succ, pow_succ, Nat.cast_succ, add_one_mul] using ih.mul n p (x l) (big l)
  refine ⟨A, C t, eq, co t, fun j => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  simpa using (sum_le_sum fun i m => excess_mono₃ ((red (V j)).mono ((e j).mono (anti (mem_range.1 m)))) le_rfl).trans (sh j t)

omit n in
theorem RelAt.out (p : ∀ j, PosDiv (V j)) {A} (x : RelAt e V (sys ⊤ A) ν ε) :
    ∃ C, 1 - rk C ≤ ν * (1 - rk A) ∧ ∀ j, exc (red (V j) (e j C)) (red (V j) A) ≤ ε * (1 - rk A) := by
  obtain ⟨B, C, eq, co, sh⟩ := x
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 eq
  exact ⟨perm g C, by simpa using co, fun j => by simpa [(e j).map_perm, excess_red_perm (p j)] using sh j⟩

omit n in
theorem exists_prod {A : ℕ → M.Sub Unit} {s : ℕ → ℝ} (b : ∀ i, Bdl (A i) ∧ ht (A i) ≤ s i * (1 - rk (A i))) (l : ℕ) :
    ∀ B, sys ⊤ B = ∏ i ∈ range l, sys ⊤ (A i) → Bdl B ∧ ht B ≤ (∑ i ∈ range l, s i) * (1 - rk B) := by
  obtain ⟨B, eq, x, y⟩ : ∃ B, sys ⊤ B = ∏ i ∈ range l, sys ⊤ (A i) ∧ Bdl B ∧ ht B ≤ (∑ i ∈ range l, s i) * (1 - rk B) := by
    induction l with
    | zero => exact ⟨⊥, rfl, by simp⟩
    | succ l ih =>
      obtain ⟨B, eq, x, y⟩ := ih
      obtain ⟨g, i⟩ := exists_indep B (A l)
      have c := Invariant.bdl_perm g (b l).1
      refine ⟨B ⊔ perm g (A l), ?_, Bdl.sup x c, ?_⟩
      · obtain ⟨S, o, o'⟩ := i
        rw [prod_range_succ, ← eq, ← sys_perm g ⊤ (A l), sys_mul (by simp) o (by simp) o']; simp
      · rw [i.ht_sup x c, i.rk_sup, sum_range_succ, Invariant.ht_perm g (b l).1, Emb.rk_eq]
        nlinarith [(b l).2, rk_le_one B, rk_le_one (A l)]
  intro B' eq'
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 (eq.trans eq'.symm)
  exact ⟨Invariant.bdl_perm g x, by rwa [Invariant.ht_perm g x, Emb.rk_eq]⟩

theorem remove_leg {k : SubField Ω} (φ : Scaling k) (σ : SitedFieldEmbedding Ω M) {A : Ω.Sub Unit} {H q d : ℝ} (proper : A ≠ ⊤) (q1 : 1 < q) (d0 : 0 ≤ d)
    (size : ∀ t ≥ 1, Bdl (σ (φ.emb t A)) ∧ ht (σ (φ.emb t A)) ≤ t * H)
    (loc : ∀ ε > 0, ∃ᶠ a : ℕ in atTop, ∃ h > 0, ∃ V : J → ℕ → M.Div, (∀ j, Windows (V j) h) ∧
      ∀ b, ∀ t ≥ 1, RelAt e (V · b) (sysMap σ (φ.flow t (φ.run (sys ⊤ A) q a))) (exp ((d * log q + ε) * a)) ε) (pos : 0 < ε) :
    ∃ᶠ a : ℕ in atTop, ∀ B, sys ⊤ B = φ.run (sys ⊤ A) q a →
      ∃ C : K.Sub Unit, 1 - rk C ≤ exp (((d + 1) * log q + ε) * a) * (1 - rk B) ∧ ∀ j, exc (e j C) (σ B) ≤ ε * (1 - rk B) := by
  have ρ : 0 < 1 - rk A := by simpa using rk_strictMono proper.lt_top
  have R : 1 ≤ (1 - rk A)⁻¹ := (one_le_inv₀ ρ).2 (by simp)
  have lq := log_pos q1
  obtain ⟨c, hc⟩ := exists_nat_gt (log (1 - rk A)⁻¹ / (ε / 4))
  have c0 : 0 < c := Nat.cast_pos.1 (hc.trans_le' (div_nonneg (log_nonneg R) (by positivity)))
  have c1 : (1 : ℝ) ≤ c := mod_cast c0
  obtain ⟨a, ⟨h, h0, V, v, rel⟩, big⟩ := ((loc (ε / 4 / c) (by positivity)).and_eventually (tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / (ε / 4)))).exists
  have a0 : 0 < a := Nat.cast_pos.1 (big.trans' (by positivity))
  rw [div_lt_iff₀ (by positivity)] at big hc
  have lim : Tendsto (fun t => a * (c * t)) atTop atTop := (tendsto_id.const_mul_atTop' c0).const_mul_atTop' a0
  have H0 : 0 ≤ H := by linarith [(size 1 le_rfl).2, Degrees.ht_nonneg (size 1 le_rfl).1]
  let D := H / (1 - rk A) / (q - 1) / (h * (ε / 2))
  have q0 := sub_pos.2 q1
  refine lim.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0, lim.eventually ((tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε / 4))).eventually_ge_atTop (D + 1))] with t t0 late B eq
  have p (b j) : PosDiv (V j b) := ⟨(v j).nonneg b, h0.trans_le ((v j).le b)⟩
  have top : sys ⊤ (σ B) = sysMap σ (φ.run (sys ⊤ A) q (a * (c * t))) := by simp [← eq]
  have all (b) := RelAt.prod (R := (1 - rk A)⁻¹ ^ a) n (p b) (fun i => rel b ((q ^ a) ^ i) (one_le_pow₀ (one_le_pow₀ q1.le))) (one_le_pow₀ R)
    (fun _ => by simp [excess_of_ge₂ (le_top (a := A)), ρ.ne']) (c * t) t0
  simp only [← map_prod, ← Scaling.run.eq_1, φ.run_run (one_pos.trans q1), ← top] at all
  choose C co sh using fun b => (all b).out (p b)
  obtain ⟨bdl, tall⟩ := exists_prod (A := fun i => σ (φ.emb (q ^ i) A)) (s := fun i => q ^ i * (H / (1 - rk A)))
    (fun i => by simpa [mul_assoc, ρ.ne'] using size _ (one_le_pow₀ (n := i) q1.le)) (a * (c * t)) (σ B) (by simp [top, Scaling.run])
  simp only [σ.rk_eq] at co sh tall
  have z := sub_nonneg.2 (rk_le_one B)
  let l := ⌊D * q ^ (a * (c * t))⌋₊ + 1
  refine ⟨(range l).inf C, (corank_finsetInf ..).trans ((sum_le_sum fun b _ => co b).trans ?_), fun j => ?_⟩
  · rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ z
    have x : (l : ℝ) ≤ exp (ε / 4 * (a * (c * t) : ℕ)) * exp (log q) ^ (a * (c * t)) := by
      rw [exp_log (by linarith)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right late (by positivity))
      push_cast [l]; linarith [Nat.floor_le (by positivity : 0 ≤ D * q ^ (a * (c * t))), one_le_pow₀ (n := a * (c * t)) q1.le]
    have y : exp ((d * log q + ε / 4 / c) * a) + 1 ≤ exp ((d * log q + ε / 4) * a) * exp (ε / 4 * a) := by
      grw [div_le_self (by positivity : 0 ≤ ε / 4) c1, ← add_one_le_exp (ε / 4 * a)]
      nlinarith [one_le_exp (by positivity : 0 ≤ (d * log q + ε / 4) * a)]
    grw [x, y, ← exp_log (inv_pos.2 ρ), hc]
    simp only [← exp_add, ← exp_nat_mul]; push_cast; exact le_of_eq (by ring_nf)
  · refine ((v j).excess_le_of_zeros_gt_poles (a := ε / 2 * (1 - rk B)) (n j _) bdl (Nat.succ_pos _ : 0 < l) (tall.trans ?_) fun b m =>
      (excess_mono₃ ((red _).mono ((e j).mono (Finset.inf_le (mem_range.2 m)))) le_rfl).trans (sh b j)).trans ?_
    · rw [← mul_assoc _ (ε / 2), ← sum_mul, geom_sum_eq q1.ne']
      refine mul_le_mul_of_nonneg_right ?_ z
      grw [sub_le_self (q ^ _) zero_le_one, Nat.cast_succ, ← Nat.lt_floor_add_one]
      exact le_of_eq (by simp only [D]; field_simp)
    · rw [show ((c * t : ℕ) : ℝ) * (ε / 4 / c) / t = ε / 4 by push_cast; field_simp]; nlinarith

omit n in
theorem exists_neutral (i : SitedFieldEmbedding M Ω) {A : Ω.Sub Unit} (p : 0 < ν) (q : 0 < ε)
    (h : ∀ δ > 0, ∃ C : M.Sub Unit, tiltHt 1 C < δ ∧ 1 - rk C ≤ ν ∧ exc (i C) A ≤ ε) : ∃ C : M.Sub Unit, Neutral C ∧ 1 - rk C ≤ 2 * ν ∧ exc (i C) A ≤ 2 * ε := by
  have least (l : Filter (M.Sub Unit)) [l.NeBot] {f : M.Sub Unit → ℝ} {b} (z : ∀ C, f C ∈ Set.Icc 0 b) :
      ∃ a, (l ⊓ .comap f (𝓝 a)).NeBot ∧ ∀ c < a, ∀ᶠ C in l, c < f C :=
    have lo : l.IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of ⟨0, fun C => (z C).1⟩
    ⟨liminf f l, neBot_inf_comap_iff_map.2 (inf_comm (𝓝 (liminf f l)) _ ▸ MapClusterPt.liminf (isCoboundedUnder_ge_of_le l fun C => (z C).2) lo),
      fun _ h => eventually_lt_of_lt_liminf h lo⟩
  let t (C : M.Sub Unit) := tiltHt 1 C
  let c (C : M.Sub Unit) := ε * (1 - rk C) + ν * exc (i C) A
  have t0 (C) : 0 ≤ t C := tiltHt_nonneg zero_le_one C
  have often : ∃ᶠ C in .comap t (𝓝 0), c C ≤ 2 * ν * ε := (Metric.nhds_basis_ball.comap t).frequently_iff.2 fun δ d =>
    (h δ d).imp fun C h => ⟨by simpa [abs_of_nonneg (t0 C)] using h.1, by simp only [c]; nlinarith [h.2.1, h.2.2]⟩
  have := (frequently_iff_neBot.1 often).mono inf_le_left
  obtain ⟨a, _, low⟩ := least (.comap t (𝓝 0)) (f := c) (b := ε + ν) fun C => by
    constructor <;> simp only [c] <;> nlinarith [rk_nonneg C, rk_le_one C, exc_nonneg (i C) A, (excess_le_rk₂ (i C) A).trans (rk_le_one _)]
  set l := Filter.comap t (𝓝 0) ⊓ .comap c (𝓝 a)
  obtain ⟨r, _, low'⟩ := least l (f := rk) fun C => ⟨rk_nonneg C, rk_le_one C⟩
  have tt : Tendsto t l (𝓝 0) := tendsto_inf_left tendsto_comap
  have tc : Tendsto c l (𝓝 a) := tendsto_inf_right tendsto_comap
  have small {f : M.Sub Unit × M.Sub Unit → M.Sub Unit} (h : ∀ x, t (f x) ≤ t x.1 + t x.2) : Tendsto f (l ×ˢ l) (.comap t (𝓝 0)) :=
    tendsto_comap_iff.2 (squeeze_zero (fun _ => t0 _) h (by simpa using (tt.comp tendsto_fst).add (tt.comp tendsto_snd)))
  have meet := small (f := fun x => x.1 ⊓ x.2) fun x => by
    obtain ⟨⟨B, b, -, u⟩, B', b', -, u'⟩ := And.intro (exists_tiltHt' zero_le_one x.1) (exists_tiltHt' zero_le_one x.2)
    linarith [tiltHt_le zero_le_one (Bdl.inf b b') (x.1 ⊓ x.2), ht_inf_le b b', dist_inf_inf B B' x.1 x.2]
  replace meet : Tendsto (fun x => x.1 ⊓ x.2) (l ×ˢ l) l := tendsto_inf.2 ⟨meet, tendsto_comap_iff.2 <| tendsto_order.2 ⟨fun b h => meet.eventually (low b h), fun b h => by
    have up := tc.eventually_lt_const (show a < a + (b - a) / 3 by linarith)
    filter_upwards [up.prod_inl l, up.prod_inr l, (small fun x => tiltHt_sup_le zero_le_one x.1 x.2).eventually (low (a - (b - a) / 3) (by linarith))] with x u v w
    have := mul_le_mul_of_nonneg_left (Hulls.excess_submodular₄ (i x.1) A (i x.2) A) p.le
    simp only [c, Function.comp, Hom.map_sup, Hom.map_inf, sup_idem, inf_idem] at u v w this ⊢
    linarith [congr(ε * $(rk_sup_add_inf x.1 x.2))]⟩⟩
  obtain ⟨C, lim⟩ := CompleteSpace.complete (f := l ⊓ .comap rk (𝓝 r)) ⟨‹_›, Metric.uniformity_basis_dist.ge_iff.2 fun δ d => by
    have up := (tendsto_inf_right (x₁ := l) (tendsto_comap (f := rk))).eventually_lt_const (show r < r + δ / 4 by linarith)
    filter_upwards [up.prod_inl _, up.prod_inr _, (meet.mono_left (prod_mono inf_le_left inf_le_left)).eventually (low' (r - δ / 4) (by linarith))] with x u v w
    rw [dist_eq_rk]; linarith [rk_sup_add_inf x.1 x.2]⟩
  have cost : c C ≤ 2 * ν * ε := by
    have cont : Continuous c := by fun_prop
    rw [tendsto_nhds_unique ((cont.tendsto C).mono_left lim) (tendsto_inf_left tc)]
    exact not_lt.1 fun h => often ((low _ h).mono fun _ => not_le.2)
  refine ⟨C, ?_, by simp only [c] at cost; constructor <;> nlinarith [rk_le_one C, exc_nonneg (i C) A]⟩
  obtain ⟨B, b, -, u⟩ := exists_tiltHt' zero_le_one C
  have : t C ≤ 0 + 0 := ge_of_tendsto' ((tendsto_inf_left tt).add (tendsto_iff_dist_tendsto_zero.1 (tendsto_id'.2 lim))) fun D => by
    obtain ⟨B, b, -, u⟩ := exists_tiltHt' zero_le_one D
    linarith [tiltHt_le zero_le_one b C, dist_triangle B D C, show dist (id D) C = dist D C from rfl]
  obtain rfl : B = C := dist_le_zero.1 (by linarith [Degrees.ht_nonneg b])
  exact ⟨b, le_antisymm (by linarith [dist_self B]) (Degrees.ht_nonneg b)⟩

end Grand.Growth
