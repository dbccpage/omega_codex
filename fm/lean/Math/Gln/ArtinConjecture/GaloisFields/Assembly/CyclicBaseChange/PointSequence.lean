import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PointSequence
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj
variable {F : Type} [Field F] [NumberField F]

def pt (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

def u (a b : Dat F) (n : ℕ) : ℂ := Z a b (pt n : ℂ) / (Real.log ((n : ℝ) + 2) : ℂ)

theorem pt_pos (n : ℕ) : 0 < pt n := by unfold pt; positivity

theorem pt_le (n : ℕ) : pt n ≤ 1 / 2 := by
  unfold pt
  exact one_div_le_one_div_of_le two_pos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem log_pt (n : ℕ) : Real.log (1 / pt n) = Real.log ((n : ℝ) + 2) := by rw [pt, one_div_one_div]

theorem log_pos' (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
  Real.log_pos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem datumInner_eq_limUnder_hyperfilter (a b : Dat F) : ip a b = limUnder (hyperfilter ℕ : Filter ℕ) (u a b) := by
  unfold ip u pt
  push_cast
  rfl

theorem pt_re (x : ℝ) (hx : 0 < x) : 0 < (x : ℂ).re := by simpa using hx

theorem log2_le {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / x) :=
  Real.log_le_log two_pos ((le_div_iff₀ h0).2 (by linarith))

theorem cs {a b : Dat F} (ha : Conv a) (hb : Conv b) {x : ℝ} (hx : 0 < x) :
    ‖Z a b x‖ ^ 2 ≤ (Z a a x).re * (Z b b x).re := by
  rw [Z_self, Z_self]
  have hA : 0 ≤ ∑' p, wt a x p := tsum_nonneg fun p => wt_nn a x p
  have hB : 0 ≤ ∑' p, wt b x p := tsum_nonneg fun p => wt_nn b x p
  have h1 : ∀ p, ‖term a b x p‖ ^ 2 = wt a x p * wt b x p := by
    intro p
    rw [norm_term, wt, wt, Complex.ofReal_re]
    ring
  refine (Real.le_sqrt (norm_nonneg _) (mul_nonneg hA hB)).1 ?_
  refine (norm_tsum_le_tsum_norm (summable_term ha hb (pt_re x hx)).norm).trans ?_
  refine Real.tsum_le_of_sum_le (fun p => norm_nonneg _) fun s => ?_
  refine Real.le_sqrt_of_sq_le ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun p _ => wt_nn a x p) (fun p _ => wt_nn b x p) (fun p _ => (h1 p).le)).trans ?_
  exact mul_le_mul (((conv_iff a).1 ha x hx).sum_le_tsum s fun p _ => wt_nn a x p)
    (((conv_iff b).1 hb x hx).sum_le_tsum s fun p _ => wt_nn b x p) (Finset.sum_nonneg fun p _ => wt_nn b x p) hA

theorem self_nn (a : Dat F) (x : ℝ) : 0 ≤ (Z a a x).re := by
  rw [Z_self]; exact tsum_nonneg fun p => wt_nn a x p

theorem u_le {a : Dat F} {C : ℝ} (hC : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → (Z a a x).re ≤ C * Real.log (1 / x)) (n : ℕ) :
    (Z a a (pt n : ℂ)).re / Real.log ((n : ℝ) + 2) ≤ C := by
  rw [div_le_iff₀ (log_pos' n), ← log_pt]
  exact hC _ (pt_pos n) (pt_le n)

theorem u_cs {a b : Dat F} (ha : Conv a) (hb : Conv b) (n : ℕ) : ‖u a b n‖ ^ 2 ≤ ‖u a a n‖ * ‖u b b n‖ := by
  have e : ∀ c : Dat F, ‖u c c n‖ = (Z c c (pt n : ℂ)).re / Real.log ((n : ℝ) + 2) := by
    intro c
    rw [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (log_pos' n).le, Z_self]
    congr 1
    rw [Z, tsum_congr fun p => term_self c (pt n) p, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun p => wt_nn c _ p)]
  rw [e, e, div_mul_div_comm, u, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (log_pos' n).le, ← sq]
  gcongr
  exact cs ha hb (pt_pos n)

theorem u_bd {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ∃ M : ℝ, ∀ n, ‖u a b n‖ ≤ M := by
  obtain ⟨ca, A, hA⟩ := ha
  obtain ⟨cb, B, hB⟩ := hb
  refine ⟨A + B, fun n => ?_⟩
  have hl := log_pos' n
  have h := u_le hA n
  have h' := u_le hB n
  have h0 := div_nonneg (self_nn a (pt n)) hl.le
  have h0' := div_nonneg (self_nn b (pt n)) hl.le
  rw [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ hl]
  have hc := cs ca cb (pt_pos n)
  have h1 : (Z a a (pt n : ℂ)).re ≤ A * Real.log ((n : ℝ) + 2) := (div_le_iff₀ hl).1 h
  have h2 : (Z b b (pt n : ℂ)).re ≤ B * Real.log ((n : ℝ) + 2) := (div_le_iff₀ hl).1 h'
  have n1 := self_nn a (pt n)
  have n2 := self_nn b (pt n)
  nlinarith [norm_nonneg (Z a b (pt n : ℂ)), sq_nonneg ((Z a a (pt n : ℂ)).re - (Z b b (pt n : ℂ)).re)]

theorem lim {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) :
    Tendsto (u a b) (hyperfilter ℕ : Filter ℕ) (𝓝 (ip a b)) := by
  obtain ⟨M, hM⟩ := u_bd ha hb
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds ((hyperfilter ℕ).map (u a b))
    (le_principal_iff.2 (Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) fun n =>
      mem_closedBall_zero_iff.2 (hM n)))
  rw [datumInner_eq_limUnder_hyperfilter]
  exact tendsto_nhds_limUnder ⟨c, hc⟩

theorem self_le {G : Type} [Field G] [NumberField G] {a : Dat F} {b : Dat G} (ha : HasFiniteNorm a) (hb : Conv b) (K₁ K₂ : ℝ) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂)
    (h : ∀ x : ℝ, 0 < x → (Z b b x).re ≤ K₁ * (Z a a x).re + K₂) : HasFiniteNorm b := by
  obtain ⟨-, C, hC⟩ := ha
  refine ⟨hb, K₁ * C + K₂ / Real.log 2, fun x hx hx' => (h x hx).trans ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [add_mul, mul_assoc, div_mul_eq_mul_div]
  refine add_le_add (mul_le_mul_of_nonneg_left (hC x hx hx') h1) ((le_div_iff₀ l2).2 ?_)
  exact mul_le_mul_of_nonneg_left (log2_le hx hx') h2

theorem fin_add {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : HasFiniteNorm (a + b) := by
  have hp : ∀ x p, wt (a + b) x p ≤ 2 * wt a x p + 2 * wt b x p := by
    intro x p
    have := qpos p.1
    rw [wt, wt, wt, mul_div_assoc', mul_div_assoc', ← add_div, Pi.add_apply, Pi.add_apply]
    gcongr
    nlinarith [norm_add_le (a p.1 (p.2 + 1)) (b p.1 (p.2 + 1)), norm_nonneg (a p.1 (p.2 + 1) + b p.1 (p.2 + 1)),
      sq_nonneg (‖a p.1 (p.2 + 1)‖ - ‖b p.1 (p.2 + 1)‖)]
  have hs : ∀ x : ℝ, 0 < x → Summable fun p => 2 * wt a x p + 2 * wt b x p := fun x hx =>
    (((conv_iff a).1 ha.1 x hx).mul_left 2).add (((conv_iff b).1 hb.1 x hx).mul_left 2)
  have hc : ∀ x : ℝ, 0 < x → Summable (wt (a + b) x) := fun x hx =>
    Summable.of_nonneg_of_le (wt_nn _ x) (hp x) (hs x hx)
  refine ⟨(conv_iff _).2 hc, ?_⟩
  obtain ⟨ca, A, hA⟩ := ha
  obtain ⟨cb, B, hB⟩ := hb
  refine ⟨2 * A + 2 * B, fun x hx hx' => ?_⟩
  rw [Z_self]
  refine ((hc x hx).tsum_le_tsum (hp x) (hs x hx)).trans ?_
  rw [Summable.tsum_add (((conv_iff a).1 ca x hx).mul_left 2) (((conv_iff b).1 cb x hx).mul_left 2),
    tsum_mul_left, tsum_mul_left, ← Z_self, ← Z_self]
  linarith [hA x hx hx', hB x hx hx']

theorem fin_scale {a b : Dat F} {C : ℝ} (ha : HasFiniteNorm a)
    (h : ∀ v m, ‖b v m‖ ≤ C * ‖a v m‖) : HasFiniteNorm b ∧ ∀ x : ℝ, 0 < x → (Z b b x).re ≤ C ^ 2 * (Z a a x).re := by
  have hp : ∀ x p, wt b x p ≤ C ^ 2 * wt a x p := by
    intro x p
    have := qpos p.1
    rw [wt, wt, mul_div_assoc']
    gcongr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ _) 2
  have hs := fun (x : ℝ) (hx : 0 < x) => ((conv_iff a).1 ha.1 x hx).mul_left (C ^ 2)
  have hc : ∀ x : ℝ, 0 < x → Summable (wt b x) := fun x hx =>
    Summable.of_nonneg_of_le (wt_nn _ x) (hp x) (hs x hx)
  have hz : ∀ x : ℝ, 0 < x → (Z b b x).re ≤ C ^ 2 * (Z a a x).re := by
    intro x hx
    rw [Z_self, Z_self, ← tsum_mul_left]
    exact (hc x hx).tsum_le_tsum (hp x) (hs x hx)
  exact ⟨self_le ha ((conv_iff _).2 hc) (C ^ 2) 0 (sq_nonneg C) le_rfl fun x hx => by simpa using hz x hx, hz⟩

theorem norm_datumInner_self {a : Dat F} (ha : HasFiniteNorm a) :
    0 ≤ (ip a a).re ∧ ‖ip a a‖ = (ip a a).re := by
  have h := lim ha ha
  have e : ∀ n, u a a n = (((Z a a (pt n : ℂ)).re / Real.log ((n : ℝ) + 2) : ℝ) : ℂ) := by
    intro n
    rw [Z_self, u, Z, tsum_congr fun p => term_self a (pt n) p, ← Complex.ofReal_tsum, Complex.ofReal_div]
  have hn : ∀ n, 0 ≤ (u a a n).re ∧ ‖u a a n‖ = (u a a n).re := by
    intro n
    have := div_nonneg (self_nn a (pt n)) (log_pos' n).le
    rw [e, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg this]
    exact ⟨this, rfl⟩
  have hr := (Complex.continuous_re.tendsto _).comp h
  exact ⟨ge_of_tendsto' hr fun n => (hn n).1, tendsto_nhds_unique (h.norm.congr fun n => (hn n).2) hr⟩

theorem bd_self {G : Type} [Field G] [NumberField G] {a : Dat F} {b : Dat G} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) {C : ℝ}
    (h : ∀ x : ℝ, 0 < x → (Z b b x).re ≤ C * (Z a a x).re) : ‖ip b b‖ ≤ C * ‖ip a a‖ := by
  rw [(norm_datumInner_self ha).2, (norm_datumInner_self hb).2]
  refine le_of_tendsto_of_tendsto' ((Complex.continuous_re.tendsto _).comp (lim hb hb))
    (((Complex.continuous_re.tendsto _).comp (lim ha ha)).const_mul C) fun n => ?_
  simp only [Function.comp_apply, u, Complex.div_ofReal_re]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (h _ (pt_pos n)) (log_pos' n).le

theorem datumInner_congr {G : Type} [Field G] [NumberField G] {a b : Dat F} {a' b' : Dat G}
    (h : ∀ x : ℝ, 0 < x → Z a b x = Z a' b' x) : ip a b = ip a' b' := by
  rw [datumInner_eq_limUnder_hyperfilter, datumInner_eq_limUnder_hyperfilter]
  congr 1
  funext n
  rw [u, u, h _ (pt_pos n)]

theorem datumInner_conj_symm {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip b a = star (ip a b) := by
  refine tendsto_nhds_unique (lim hb ha) (((lim ha hb).star).congr fun n => ?_)
  have hq := fun p : RamanujanSelberg.Pl F × ℕ => qpos p.1
  simp only [u, Z, star_div₀, tsum_star, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine tsum_congr fun p => ?_
  have e : ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + (pt n : ℂ)))) =
      (((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + pt n)) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow (hq p).le]
    rfl
  rw [term, term, e, map_div₀, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj]
  rw [mul_comm]

theorem datumInner_add_left {a b c : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hc : HasFiniteNorm c) : ip (a + b) c = ip a c + ip b c := by
  refine tendsto_nhds_unique (lim (fin_add ha hb) hc) (((lim ha hc).add (lim hb hc)).congr fun n => ?_)
  have hz := pt_re _ (pt_pos n)
  rw [u, u, u, ← add_div, Z, Z, Z, ← (summable_term ha.1 hc.1 hz).tsum_add (summable_term hb.1 hc.1 hz)]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [term, Pi.add_apply]
  ring

theorem fin_smul {a : Dat F} (z : ℂ) (ha : HasFiniteNorm a) : HasFiniteNorm (z • a) :=
  (fin_scale (C := ‖z‖) ha fun v m => by simp).1

theorem datumInner_smul_left {a b : Dat F} (z : ℂ) (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip (z • a) b = z * ip a b := by
  refine tendsto_nhds_unique (lim (fin_smul z ha) hb) (((lim ha hb).const_mul z).congr fun n => ?_)
  rw [u, u, mul_div_assoc', Z, Z, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [term, Pi.smul_apply, smul_eq_mul]
  ring

theorem datumInner_cauchy_schwarz {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ‖ip a b‖ ^ 2 ≤ ‖ip a a‖ * ‖ip b b‖ :=
  le_of_tendsto_of_tendsto' ((lim ha hb).norm.pow 2) ((lim ha ha).norm.mul (lim hb hb).norm) fun n => u_cs ha.1 hb.1 n

theorem pt_tend : Tendsto pt atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall pt_pos⟩
  exact (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop 1

theorem hyp_le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

theorem datumInner_eq_of_pair {a b : Dat F} {c : ℂ} (h : Pair a b c) : ip a b = c := by
  rw [datumInner_eq_limUnder_hyperfilter]
  refine Tendsto.limUnder_eq (((h.2.2.comp pt_tend).congr fun n => ?_).mono_left hyp_le)
  simp only [Function.comp_apply, u, log_pt]

theorem pair_fin {a : Dat F} {c : ℂ} (h : Pair a a c) : HasFiniteNorm a := by
  obtain ⟨ca, -, hl⟩ := h
  refine ⟨ca, ?_⟩
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Z a a x / (Real.log (1 / x) : ℂ)‖ < ‖c‖ + 1 :=
    hl.norm.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨d, hd0, hd⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 he
  have hd0' : (0 : ℝ) < min d (1 / 2) / 2 := by
    have : (0 : ℝ) < d := hd0
    positivity
  set e := min d (1 / 2) / 2 with hE
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨‖c‖ + 1 + (Z a a (e : ℂ)).re / Real.log 2, fun x hx hx' => ?_⟩
  have hL := l2.trans_le (log2_le hx hx')
  have hK := self_nn a e
  rw [add_mul]
  rcases lt_or_ge x e with hlt | hge
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hxd : x < d := by
      have := min_le_left d (1 / 2)
      linarith
    have : ‖Z a a x / (Real.log (1 / x) : ℂ)‖ < ‖c‖ + 1 := hd ⟨hx, hxd⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL] at this
    exact (Complex.re_le_norm _).trans this.le
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    refine mul_le_mul ?_ (log2_le hx hx') l2.le hK
    rw [Z_self, Z_self]
    refine ((conv_iff a).1 ca x hx).tsum_le_tsum (fun p => ?_) ((conv_iff a).1 ca e hd0')
    have := qpos p.1
    unfold wt
    gcongr
    exact (one_lt_residueCard₁₈ p.1).le

theorem datumInner_congr_ae {a a' b : Dat F} {ϑ : ℝ} (hϑ : 0 < ϑ) (ha : Bd ϑ a) (ha' : Bd ϑ a') (he : EqAtAlmostAllPlaces a a')
    (fa : HasFiniteNorm a) (fb : HasFiniteNorm b) (hb : Bd ϑ b) : HasFiniteNorm a' ∧ ip a' b = ip a b := by
  obtain ⟨A, A0, hA⟩ := bd_pos ha
  obtain ⟨A', A0', hA'⟩ := bd_pos ha'
  obtain ⟨B, B0, hB⟩ := bd_pos hb
  let T : Finset (RamanujanSelberg.Pl F) := (eventually_cofinite.1 he).toFinset
  have hT : ∀ p : RamanujanSelberg.Pl F × ℕ, p.1 ∉ T → a p.1 (p.2 + 1) = a' p.1 (p.2 + 1) := by
    intro p hp
    have : ∀ m, 0 < m → a p.1 m = a' p.1 m := by simpa [T] using hp
    exact this _ (Nat.succ_pos _)
  have gn := gm_nn T (mul_nonneg A0' A0') ϑ
  have gs := gm_sum T (A' * A') hϑ
  have hw : ∀ x : ℝ, 0 < x → ∀ p, wt a' x p ≤ wt a x p + gm T (A' * A') ϑ p := by
    intro x hx p
    rw [← norm_self, ← norm_self]
    by_cases hp : p.1 ∈ T
    · exact (bd2 A0' A0' hA' hA' (pt_re x hx).le hp).trans (le_add_of_nonneg_left (norm_nonneg _))
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (gn p))
      simp only [term, hT p hp]
  have hc : ∀ x : ℝ, 0 < x → Summable (wt a' x) := fun x hx =>
    Summable.of_nonneg_of_le (wt_nn _ x) (hw x hx) (((conv_iff a).1 fa.1 x hx).add gs)
  have fa' : HasFiniteNorm a' := self_le fa ((conv_iff _).2 hc) 1 (∑' p, gm T (A' * A') ϑ p) zero_le_one (tsum_nonneg gn) fun x hx => by
    rw [Z_self, Z_self, one_mul, ← ((conv_iff a).1 fa.1 x hx).tsum_add gs]
    exact (hc x hx).tsum_le_tsum (hw x hx) (((conv_iff a).1 fa.1 x hx).add gs)
  refine ⟨fa', ?_⟩
  let g := fun p => gm T (A' * B) ϑ p + gm T (A * B) ϑ p
  have hgs : Summable g := (gm_sum T (A' * B) hϑ).add (gm_sum T (A * B) hϑ)
  have hd : ∀ n, ‖u a' b n - u a b n‖ ≤ (∑' p, g p) / Real.log ((n : ℝ) + 2) := by
    intro n
    have hz := pt_re _ (pt_pos n)
    rw [u, u, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (log_pos' n).le]
    refine div_le_div_of_nonneg_right ?_ (log_pos' n).le
    rw [Z, Z, ← (summable_term fa'.1 fb.1 hz).tsum_sub (summable_term fa.1 fb.1 hz)]
    refine tsum_of_norm_bounded hgs.hasSum fun p => ?_
    by_cases hp : p.1 ∈ T
    · exact (norm_sub_le _ _).trans (add_le_add (bd2 A0' B0 hA' hB hz.le hp) (bd2 A0 B0 hA hB hz.le hp))
    · rw [show term a' b (pt n : ℂ) p = term a b (pt n : ℂ) p by simp only [term, hT p hp], sub_self, norm_zero]
      exact add_nonneg (gm_nn T (mul_nonneg A0' B0) ϑ p) (gm_nn T (mul_nonneg A0 B0) ϑ p)
  have hl : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : Tendsto (fun n => u a' b n - u a b n) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    (squeeze_zero_norm hd (hl.const_div_atTop _)).mono_left hyp_le
  exact sub_eq_zero.1 (tendsto_nhds_unique ((lim fa' fb).sub (lim fa fb)) h0)

theorem tw {a η : Dat F} {C : ℝ} (ha : HasFiniteNorm a) (h : ∀ v m, ‖η v m‖ ≤ C) :
    HasFiniteNorm (η * a) ∧ ‖ip (η * a) (η * a)‖ ≤ C ^ 2 * ‖ip a a‖ ∧ ∀ b, ip (η * a) b = ip a (star η * b) := by
  obtain ⟨hf, hz⟩ := fin_scale (b := η * a) (C := C) ha fun v m => by
    rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (h v m) (norm_nonneg _)
  refine ⟨hf, bd_self ha hf hz, fun b => datumInner_congr fun x _ => tsum_congr fun p => ?_⟩
  simp only [term, Pi.mul_apply, Pi.star_apply, star_mul', star_star]
  ring

theorem fin_map {G : Type} [Field G] [NumberField G] {a : Dat F} {b : Dat G} {C : ℝ} (hC : 0 ≤ C) (ha : HasFiniteNorm a)
    (hb : Conv b) (h : ∀ x : ℝ, 0 < x → (Z b b x).re ≤ C * (Z a a x).re) : HasFiniteNorm b ∧ ‖ip b b‖ ≤ C * ‖ip a a‖ :=
  have fb : HasFiniteNorm b := self_le ha hb C 0 hC le_rfl fun x hx => by simpa using h x hx
  ⟨fb, bd_self ha fb h⟩

end ArtinGaloisProofs.PointSequence

namespace ArtinGalois.EN
open ArtinGaloisProofs.PointSequence
theorem innerProductOfAdjoint_holds : InnerProductOfAdjoint := fun hA F K _ _ _ _ _ => by
  obtain ⟨hZ, hI, hR, -, -⟩ := hA F K
  refine ⟨fun a b c z ha hb hc => ⟨fin_add ha hb, fin_smul z ha, datumInner_add_left ha hb hc, datumInner_smul_left z ha hb,
      datumInner_conj_symm ha hb, (norm_datumInner_self ha).1, datumInner_cauchy_schwarz ha hb⟩,
    fun a b c h => ⟨datumInner_eq_of_pair h, fun e => by subst e; exact pair_fin h⟩,
    fun a a' b ϑ hϑ ha ha' he fa fb hb => datumInner_congr_ae hϑ ha ha' he fa fb hb,
    fun a η C ha h => tw ha h, fun a b ha hb => ?_⟩
  have hn : (0 : ℝ) ≤ (Module.finrank F K : ℝ) := Nat.cast_nonneg _
  have h1 := fin_map hn hb (hI b 1 hb.1 one_pos).1 fun x hx => (hI b x hb.1 hx).2
  have h2 := fin_map hn ha (hR a 1 ha.1 one_pos).1 fun x hx => (hR a x ha.1 hx).2
  exact ⟨h1.1, h2.1, datumInner_congr fun x hx => hZ b a x hb.1 ha.1 (pt_re x hx), h1.2, h2.2⟩
end ArtinGalois.EN
