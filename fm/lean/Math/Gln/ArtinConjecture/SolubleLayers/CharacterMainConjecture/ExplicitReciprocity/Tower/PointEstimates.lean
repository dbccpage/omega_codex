import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {U : Unif p K} {b : K} {x y : TiltCp p} {s r r' e ε : ℝ}

def sz (s r : ℝ) : ℝ := (-Real.log r)⁻¹ ^ s

theorem inv_neg_log_nonneg (h0 : 0 ≤ r) (h1 : r < 1) : 0 ≤ (-Real.log r)⁻¹ := inv_nonneg.2 (neg_nonneg.2 (Real.log_nonpos h0 h1.le))
theorem sz_nonneg (h0 : 0 ≤ r) (h1 : r < 1) : 0 ≤ sz s r := Real.rpow_nonneg (inv_neg_log_nonneg h0 h1) _
theorem sz_zero (hs : 0 < s) : sz s 0 = 0 := by simp [sz, hs.ne']
theorem sz_pos (h0 : 0 < r) (h1 : r < 1) : 0 < sz s r := Real.rpow_pos_of_pos (inv_pos.2 (neg_pos.2 (Real.log_neg h0 h1))) _

theorem sz_strict (hs : 0 < s) : StrictMonoOn (sz s) (Set.Ico 0 1) := fun r a r' b h => by
  obtain rfl | h0 := a.1.eq_or_lt
  · rw [sz_zero hs]; exact sz_pos h b.2
  exact Real.rpow_lt_rpow (inv_neg_log_nonneg a.1 a.2) (inv_strictAnti₀ (neg_pos.2 (Real.log_neg (h0.trans h) b.2)) (neg_lt_neg (Real.log_lt_log h0 h))) hs

theorem sz_mono (hs : 0 < s) (h0 : 0 ≤ r) (h : r ≤ r') (h1 : r' < 1) : sz s r ≤ sz s r' :=
  (sz_strict hs).monotoneOn ⟨h0, h.trans_lt h1⟩ ⟨h0.trans h, h1⟩ h

theorem sz_rpow (hs : 0 < s) (h0 : 0 ≤ r) (h1 : r < 1) (he : 0 < e) : sz s (r ^ e) = sz s r / e ^ s := by
  obtain rfl | h := h0.eq_or_lt
  · simp [sz_zero hs, he.ne']
  rw [sz, sz, ← Real.div_rpow (inv_neg_log_nonneg h0 h1) he.le, Real.log_rpow h]; congr 1; simp [div_eq_mul_inv]

def cs (s : ℝ) : ℝ := (s * Real.exp (-1)) ^ s
theorem cs_pos (hs : 0 < s) : 0 < cs s := by unfold cs; positivity

theorem rpow_eq_sz (hs : 0 < s) (h0 : 0 < r) (h1 : r < 1) (he : 0 < e) :
    e ^ s * r ^ e = (s * (e * -r.log / s * Real.exp (-(e * -r.log / s)))) ^ s * sz s r := by
  have l := neg_pos.2 (Real.log_neg h0 h1)
  have : r ^ e = Real.exp (-(e * -r.log / s)) ^ s := by rw [← Real.exp_mul, Real.rpow_def_of_pos h0]; congr 1; field_simp
  rw [this, sz]
  generalize -r.log = u at *
  rw [← Real.mul_rpow he.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp

theorem le_sz (hs : 0 < s) (h0 : 0 ≤ r) (h1 : r < 1) (he : 0 < e) : e ^ s * r ^ e ≤ cs s * sz s r := by
  obtain rfl | h := h0.eq_or_lt
  · simp [sz_zero hs, he.ne']
  have l := neg_pos.2 (Real.log_neg h h1)
  have := sz_nonneg (s := s) h0 h1
  rw [rpow_eq_sz hs h h1 he, cs]; gcongr; exact Real.mul_exp_neg_le_exp_neg_one _

theorem exists_eq_sz (hs : 0 < s) (h0 : 0 < r) (h1 : r < 1) : ∃ e : ℝ, 0 < e ∧ e ^ s * r ^ e = cs s * sz s r := by
  have l := neg_pos.2 (Real.log_neg h0 h1)
  exact ⟨_, div_pos hs l, by rw [rpow_eq_sz hs h0 h1 (div_pos hs l), div_mul_cancel₀ _ l.ne', div_self hs.ne', one_mul, cs]⟩

theorem generic {σ : Type} {A a : σ → ℝ} (hA : ∀ k, 0 < A k) (hi : Function.Injective A) (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (he : 0 < e)
    (h : Tendsto (fun k => A k * a k ^ e) cofinite (𝓝 0)) {o : σ} (ho : 0 < a o) :
    ∀ᶠ e in 𝓝[>] e, ∀ (u : σ → ℂ_[p]) S, HasSum u S → (∀ k, ‖u k‖ = A k * a k ^ e) → A o * a o ^ e ≤ ‖S‖ := by
  obtain ⟨m, m0, m1⟩ := exists_between (mul_pos (hA o) (Real.rpow_pos_of_pos ho e))
  obtain ⟨F, hF⟩ := (eventually_cofinite.1 (h.eventually_le_const m0)).exists_finset
  have pos k (hk : k ∈ F) : 0 < a k := (h0 k).lt_of_ne' fun z => (hF k).1 hk (by simp [z, he.ne', m0.le])
  have ne : ∀ᶠ e in 𝓝[>] e, ∀ k ∈ F, ∀ l ∈ F, e ≠ ((A k).log - (A l).log) / ((a l).log - (a k).log) :=
    (eventually_all_finset F).2 fun _ _ => (eventually_all_finset F).2 fun _ _ => (nhdsGT_le_nhdsNE e).trans (nhdsNE_le_cofinite e) (eventually_cofinite_ne _)
  filter_upwards [ne, self_mem_nhdsWithin, nhdsWithin_le_nhds (((Real.continuousAt_const_rpow (b := e) ho.ne').tendsto.const_mul (A o)).eventually_const_lt m1)]
    with e' ne (le : e < e') (m2 : m < _) u S hS hu
  have oF := (hF o).2 m1.not_ge
  have big : A o * a o ^ e' ≤ ‖∑ k ∈ F, u k‖ := by
    rw [← hu, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨o, oF⟩ fun k hk l hl n q => ne k hk l hl ?_]
    · exact Finset.le_sup' (‖u ·‖) oF
    have lg k (hk : k ∈ F) : ‖u k‖.log = (A k).log + e' * (a k).log := by
      rw [hu, Real.log_mul (hA k).ne' (Real.rpow_pos_of_pos (pos k hk) _).ne', Real.log_rpow (pos k hk)]
    have := (q ▸ lg k hk).symm.trans (lg l hl)
    exact eq_div_of_mul_eq (fun z => n (hi (Real.log_injOn_pos (hA k) (hA l) (by linear_combination this + e' * z)))) (by linarith)
  rwa [neq ((Ser.hasSum_norm_le (F.hasSum_iff_compl.1 hS) m0.le fun k => ?_).trans_lt (m2.trans_le big))]
  exact (hu k).trans_le ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' (h0 _) (h1 _) he.le le.le) (hA _).le).trans
    (not_not.1 (mt (hF _).2 k.2)))

def mono (N k : ℕ) (x y : TiltCp p) : TiltCp p := frobeniusZPow p (-N) y ^ k * frobeniusZPow p (-N) x ^ (p ^ N - k)

theorem mono_le (N k : ℕ) (hx : ‖x‖ ≤ 1) : ‖mono N k x y‖ ≤ ‖y‖ ^ ((p ^ N : ℝ)⁻¹ * k) :=
  nmul' (by rw [norm_pow, norm_frobeniusIterate, Real.rpow_mul_natCast (norm_nonneg _), zpow_neg, zpow_natCast]) (npow (norm_frobenius_le_one hx _) _)

theorem mono_lt {N k : ℕ} (hk : k ∈ Finset.Ioo 0 (p ^ N)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖mono N k x y‖ < 1 :=
  (mono_le N k hx).trans_lt (Real.rpow_lt_one (norm_nonneg _) hy (by have := hp.1.pos; have := (Finset.mem_Ioo.1 hk).1; positivity))

theorem choose_sz (s0 : 0 < s) (s1 : s < 1) {N k : ℕ} (hk : k ∈ Finset.Ioo 0 (p ^ N)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) :
    ‖((p ^ N).choose k : ℂ_[p])‖ * sz s ‖mono N k x y‖ ≤ ‖(p : ℂ_[p])‖ ^ (1 - s) * sz s ‖y‖ := by
  obtain ⟨k0, k1⟩ := Finset.mem_Ioo.1 hk
  have p0 := hp.1.pos
  have dv {a b : ℕ} (h : a ∣ b) : ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
    obtain ⟨c, rfl⟩ := h; rw [Nat.cast_mul]; exact nmul' le_rfl (IsUltrametricDist.norm_natCast_le_one _ c)
  have h1 := dv (hp.1.dvd_choose_pow k0.ne' k1.ne)
  have h2 : ‖((p ^ N).choose k : ℂ_[p])‖ ≤ (p ^ N : ℝ)⁻¹ * k := (dv (Nat.ordProj_dvd _ p)).trans (by
    have e := Nat.factorization_choose_prime_pow_add_factorization hp.1 k1.le k0.ne'
    generalize ((p ^ N).choose k).factorization p = m at e
    rw [Nat.cast_pow, norm_pow, LF.norm_p, inv_pow, le_inv_mul_iff₀' (by positivity), ← e, pow_add, inv_mul_cancel_left₀ (by positivity)]
    exact_mod_cast Nat.ordProj_le p k0.ne')
  have t0 : 0 < (p ^ N : ℝ)⁻¹ * k := by positivity
  have h3 := sz_mono s0 (norm_nonneg _) (mono_le N k hx) (Real.rpow_lt_one (norm_nonneg _) hy t0)
  rw [sz_rpow s0 (norm_nonneg _) hy t0, le_div_iff₀' (by positivity)] at h3
  have := sz_nonneg (s := s) (norm_nonneg _) (mono_lt hk hx hy)
  have := sub_pos.2 s1
  calc _ = ‖((p ^ N).choose k : ℂ_[p])‖ ^ (1 - s) * (‖((p ^ N).choose k : ℂ_[p])‖ ^ s * sz s ‖mono N k x y‖) := by
        rw [← mul_assoc, ← Real.rpow_add' (norm_nonneg _) (by simp)]; simp
    _ ≤ _ := mul_le_mul (by gcongr) (le_trans (by gcongr) h3) (by positivity) (by positivity)

variable (U) in
theorem lam_add (h0 : b ≠ 0) (h1 : ‖b‖ < 1) (r0 : 0 ≤ r) (r1 : r < 1) (hε : 0 < ε) (τ) : ∀ᶠ N in atTop, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖lam U b τ (x + y) - lam U b τ x - lam U b τ y - ∑ k ∈ .Ioo 0 (p ^ N), (p ^ N).choose k * lam U b τ (mono N k x y)‖ ≤ ε := by
  have hs := eventually_cofinite.1 ((null (norm_pos_iff.2 h0) h1 r0 r1 (pow_pos (pR0 (p := p)) (U.d τ)) (one_lt_Q U)).eventually_le_const hε)
  filter_upwards [hs.eventually_all.2 fun i _ => ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mixed p).lt).const_mul ‖τ b ^ (-i)‖).eventually_le_const
    ((mul_zero _).trans_lt hε)] with N hN x y hx hy
  have S {x} (h : ‖x‖ ≤ r) := hasSum_lam U h0 h1 τ (y := x) (h.trans_lt r1)
  refine Ser.hasSum_norm_le ((((S (norm_add_le_of_le_ultrametric₄ hx hy)).sub (S hx)).sub (S hy)).sub
    (hasSum_sum fun k hk => (hasSum_lam U h0 h1 τ (mono_lt hk (hx.trans r1.le) (hy.trans_lt r1))).mul_left _)) hε.le fun i => ?_
  obtain ⟨l, hl⟩ : ∃ l : ℤ, U.d τ + U.f * i = l := ⟨_, rfl⟩
  have pw (x : TiltCp p) : sharp (frobeniusZPow p (l - N) x) ^ p ^ N = sharp (frobeniusZPow p l x) := by rw [← map_pow, frobenius_pow_prime_pow, add_sub_cancel]
  refine le_of_eq_of_le (b := ‖τ b ^ (-i) * (sharp (frobeniusZPow p l (x + y)) - (sharp (frobeniusZPow p (l - N) y) + sharp (frobeniusZPow p (l - N) x)) ^ p ^ N)‖) (congrArg norm ?_) ?_
  · rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico, ← Finset.add_sum_Ioo_eq_sum_Ico (pow_pos hp.1.pos N)]
    simp only [term, hl]
    simp only [mul_left_comm _ (τ b ^ (-i)), ← Finset.mul_sum, mono, map_mul, map_pow, frobenius_frobenius, ← sub_eq_add_neg, Nat.sub_zero, pw,
      Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.cast_comm]
    push_cast; ring
  rw [norm_mul]
  by_cases hi : ‖b‖ ^ (-i) * r ^ ((p : ℝ) ^ U.d τ * (p ^ U.f) ^ i) ≤ ε
  · rw [norm_zpow, LF.norm_emb]
    have k {x : TiltCp p} (h : ‖x‖ ≤ r) : ‖sharp (frobeniusZPow p l x)‖ ≤ r ^ ((p : ℝ) ^ U.d τ * (p ^ U.f) ^ i) := by
      rw [norm_sharp, norm_frobeniusIterate, ← hl, zpow_add₀ pR0.ne', zpow_mul, zpow_natCast, zpow_natCast]; gcongr
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_of_le_ultrametric₂ (k (norm_add_le_of_le_ultrametric₄ hx hy)) ?_) (by positivity)).trans hi
    rw [norm_pow]
    rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max (sharp (frobeniusZPow p (l - N) y)) (sharp (frobeniusZPow p (l - N) x))) with h | h <;>
      exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (by rw [← norm_pow, pw]; exact k ‹_›)
  · refine (mul_le_mul_of_nonneg_left (CongruentModP.root ?_) (norm_nonneg _)).trans (hN i hi)
    rw [add_comm, map_add]; exact (CongruentModP.self (norm_frobenius_le_one (hy.trans r1.le) _)).add (.self (norm_frobenius_le_one (hx.trans r1.le) _))

variable (U) in
structure Slope (j : ℕ) (s : ℝ) : Prop where
  ne : j ≠ 0
  pos : 0 < s
  lt : s < 1
  eq : ‖U.π ^ j‖⁻¹ = ((p : ℝ) ^ U.f) ^ s

variable (U) in
def LL {j : ℕ} (τ : Emb p K) (y : Fin j → TiltCp p) : ℂ_[p] := ∑ c, τ (U.π ^ c.1) * lam U (U.π ^ j) τ (y c)

variable (U) in
def wt (s : ℝ) (τ : Emb p K) : ℝ := cs s / ((p : ℝ) ^ U.d τ) ^ s

namespace Slope
variable {j : ℕ} (h : Slope U j s) (τ : Emb p K)
include h

theorem b0 : U.π ^ j ≠ 0 := pow_ne_zero _ U.ne
theorem b1 : ‖U.π ^ j‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) U.lt h.ne
theorem θ_lt : ‖(p : ℂ_[p])‖ ^ (1 - s) < 1 := Real.rpow_lt_one (norm_nonneg _) (mixed p).lt (sub_pos.2 h.lt)
theorem wt_pos : 0 < wt U s τ := div_pos (cs_pos h.pos) (by have := hp.1.pos; positivity)
theorem wt_le : wt U s τ ≤ cs s := div_le_self (cs_pos h.pos).le (Real.one_le_rpow (one_le_pow₀ pR.le) h.pos.le)

theorem zpow (i : ℤ) : ‖U.π ^ j‖ ^ (-i) = (((p : ℝ) ^ U.f) ^ i) ^ s := by
  rw [← inv_zpow', h.eq, Real.rpow_zpow_comm (by positivity)]

theorem lam_le (hy : ‖y‖ < 1) : ‖lam U (U.π ^ j) τ y‖ ≤ wt U s τ * sz s ‖y‖ := IsUltrametricDist.norm_tsum_le_of_forall_le fun i => by
  have := hp.1.pos
  rw [norm_term, h.zpow, wt, div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  exact le_sz h.pos (norm_nonneg _) hy (by positivity)

theorem add_le (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖lam U (U.π ^ j) τ (x + y) - lam U (U.π ^ j) τ x - lam U (U.π ^ j) τ y‖ ≤ wt U s τ * (‖(p : ℂ_[p])‖ ^ (1 - s) * sz s ‖y‖) := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  have w := h.wt_pos τ
  have := sz_nonneg (s := s) (norm_nonneg _) hy
  have h0 : 0 < ε := lt_of_le_of_lt (by positivity) hε
  obtain ⟨N, hN⟩ := (lam_add U h.b0 h.b1 (by positivity) (max_lt hx hy) h0 τ).exists
  refine nle (hN x y le_sup_left le_sup_right) (norm_sum_le_of_le_ultrametric h0.le fun k hk => le_trans ?_ hε.le)
  grw [norm_mul, h.lam_le τ (mono_lt hk hx.le hy), mul_left_comm, choose_sz h.pos h.lt hk hx.le hy]

theorem dominant {y : Fin j → TiltCp p} (hy : ∀ c, ‖y c‖ < 1) {c} (hc : 0 < ‖y c‖) {v : ℝ} (hv : 0 < v) :
    ∃ u, 0 < u ∧ u ≤ v ∧ v < u * p ^ U.f ∧ ∀ e₀ > 0, ∀ᶠ e : ℝ in 𝓝[>] e₀, ∀ y' : Fin j → TiltCp p, (∀ c, ‖y' c‖ = ‖y c‖ ^ e) →
      ‖U.π ^ c.1‖ * (u ^ s * ‖y c‖ ^ (u * e)) / ((p : ℝ) ^ U.d τ) ^ s ≤ ‖LL U τ y'‖ := by
  have p0 := hp.1.pos
  have d0 : (0 : ℝ) < p ^ U.d τ := by positivity
  have π0 := norm_pos_iff.2 U.ne
  obtain ⟨i, i1, i2⟩ := exists_mem_Ico_zpow (div_pos hv d0) (one_lt_Q U)
  rw [div_lt_iff₀' d0, zpow_add_one₀ (by positivity), ← mul_assoc] at i2
  refine ⟨_, by positivity, (le_div_iff₀' d0).1 i1, i2, fun e₀ he₀ => ?_⟩
  let A (k : Fin j × ℤ) := ‖U.π ^ k.1.1‖ * ‖U.π ^ j‖ ^ (-k.2)
  let a (k : Fin j × ℤ) := ‖y k.1‖ ^ ((p : ℝ) ^ U.d τ * (p ^ U.f) ^ k.2)
  have ha k (e : ℝ) : a k ^ e = (‖y k.1‖ ^ e) ^ ((p : ℝ) ^ U.d τ * (p ^ U.f) ^ k.2) := by
    simp only [a, ← Real.rpow_mul (norm_nonneg _), mul_comm e]
  have nl {e : ℝ} (he : 0 < e) : Tendsto (fun k => A k * a k ^ e) cofinite (𝓝 0) := fun t ht => by
    have := fun c : Fin j => (null (norm_pos_iff.2 h.b0) h.b1 (by positivity) (Real.rpow_lt_one (norm_nonneg _) (hy c) he) d0 (one_lt_Q U)).const_mul ‖U.π ^ c.1‖
    simp only [mul_zero, ← mul_assoc] at this
    simp only [ha]
    exact (Set.finite_univ.prod (eventually_cofinite.1 (eventually_all.2 fun c => (this c).eventually_mem ht))).subset fun k hk => ⟨trivial, fun h => hk (h k.1)⟩
  have inj : Function.Injective A := fun k l q => by
    simp only [A, norm_pow] at q
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ π0.ne', zpow_right_inj₀ π0 U.lt.ne] at q
    have : NeZero j := ⟨h.ne⟩
    exact Prod.swap_injective ((Int.divModEquiv j).symm.injective.comp (neg_injective.prodMap Function.injective_id) (by simp; linarith))
  filter_upwards [self_mem_nhdsWithin, generic (p := p) (A := A) (a := a) (o := (c, i)) (fun _ => by simp only [A, norm_pow]; positivity) inj (fun _ => by positivity)
    (fun _ => Real.rpow_le_one (norm_nonneg _) (hy _).le (by positivity)) he₀ (nl he₀) (Real.rpow_pos_of_pos hc _)] with e he H y' hy'
  let u (k : Fin j × ℤ) := τ (U.π ^ k.1.1) * term U (U.π ^ j) τ (y' k.1) k.2
  have hu k : ‖u k‖ = A k * a k ^ e := by rw [norm_mul, LF.norm_emb, norm_term, hy', ha, ← mul_assoc]
  have su : Summable u := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun k => (hu k).le) (nl (lt_trans he₀ he)))
  have := H u _ su.hasSum hu
  simp only [su.tsum_prod, tsum_fintype, u, tsum_mul_left, A, a, h.zpow, ← Real.rpow_mul (norm_nonneg _)] at this
  refine le_of_eq_of_le ?_ this
  rw [Real.mul_rpow d0.le (by positivity), div_eq_iff (by positivity)]; ring

theorem sharp_low {y : Fin j → TiltCp p} (hy : ∀ c, ‖y c‖ < 1) {o} (ho : 0 < ‖y o‖) {γ : ℝ} (γ0 : 0 < γ) (γ1 : γ < 1) :
    ∃ e₀ > 0, ∀ᶠ e : ℝ in 𝓝[>] e₀, 1 ≤ e ∧ e ≤ p ^ U.f ∧ ∀ y' : Fin j → TiltCp p, (∀ c, ‖y' c‖ = ‖y c‖ ^ e) →
      ∀ c : Fin j, γ * wt U s τ * (‖U.π ^ c.1‖ * sz s ‖y' c‖) ≤ ‖LL U τ y'‖ := by
  have : Nonempty (Fin j) := ⟨o⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun c : Fin j => ‖U.π ^ c.1‖ * sz s ‖y c‖
  have m0 : 0 < ‖y m‖ := (norm_nonneg _).lt_of_ne' fun z => (hm o).not_gt (by
    rw [z, sz_zero h.pos, mul_zero]; exact mul_pos (norm_pos_iff.2 (pow_ne_zero _ U.ne)) (sz_pos ho (hy o)))
  obtain ⟨v, v0, hv⟩ := exists_eq_sz h.pos m0 (hy m)
  obtain ⟨u, u0, u1, u2, H⟩ := h.dominant τ hy m0 v0
  have hc : Continuous fun e : ℝ => (u * e) ^ s * ‖y m‖ ^ (u * e) :=
    ((Real.continuous_rpow_const h.pos.le).mul (Real.continuous_const_rpow m0.ne')).comp (continuous_const.mul continuous_id)
  have t := hc.tendsto (v / u)
  rw [mul_div_cancel₀ _ u0.ne', hv] at t
  refine ⟨_, div_pos v0 u0, ?_⟩
  filter_upwards [H _ (div_pos v0 u0), Icc_mem_nhdsGT ((div_lt_iff₀' u0).2 u2),
    (t.mono_left nhdsWithin_le_nhds).eventually_const_le (mul_lt_of_lt_one_left (mul_pos (cs_pos h.pos) (sz_pos m0 (hy m))) γ1)] with e H he k
  have e1 := ((one_le_div u0).2 u1).trans he.1
  have w := h.wt_pos τ
  refine ⟨e1, he.2, fun y' hy' c => le_trans ?_ (H y' hy')⟩
  rw [hy', sz_rpow h.pos (norm_nonneg _) (hy c) (by positivity), ← mul_div_assoc]
  grw [hm c]
  rw [Real.mul_rpow u0.le (by positivity), mul_right_comm, ← div_le_iff₀ (by positivity)] at k
  grw [← k]
  exact le_of_eq (by rw [wt]; ring)
end Slope
end ArtinSoluble.C.Rec.Tower₄
