import Gln.GaussianModel.FiniteCovers.Converse.Boxes.TwistedReading

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy
open Integers (PrimePlace window)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass} {X : CoverModelData K} {y z : L.SubspaceFlag}

theorem norm_twistedReading (D) (ω) (y : L.SubspaceFlag) : ‖rd D ω y‖ = ‖y‖ := (spec D ω).norm y

theorem pair_le_pair_twistedReading (D) (ω) (y z : L.SubspaceFlag) : pair y z ≤ pair (rd D ω y) (rd D ω z) := (spec D ω).pair_le y z

theorem l2Dist_twistedReading_le (D) (ω) (y z : L.SubspaceFlag) : d2 (rd D ω y) (rd D ω z) ≤ d2 y z := (spec D ω).d2_le y z

theorem twistedReading_add (a : y.In S.ConstW) (b : z.In S.ConstW) (ω) : rd S.D ω (y + z) = rd S.D ω y + rd S.D ω z := by
  have s := spec S.D ω
  have e (r t) : rk (rd S.D ω y r ⊓ rd S.D ω z t) = rk (y r ⊓ z t) :=
    (congrArg rk (redAt_inf (neutral_of_const S a r) (neutral_of_const S b t))).symm.trans (s.rk_eq _)
  have f (y : L.SubspaceFlag) (t) : rk (rd S.D ω y t) = rk (y t) := s.rk_eq _
  have u := hoeffding (rd S.D ω y) (rd S.D ω z)
  have v := hoeffding y z
  simp only [e, f, rk_top, Nat.card_unique, Nat.cast_one, s.mean] at u v
  have w := pow_le_pow_left₀ (d2_nonneg ..) ((l2Dist_twistedReading_le S.D ω (y + z) y).trans (d2_add_self ..).le) 2
  have x := d2_add_sq_le (rd S.D ω (y + z)) (rd S.D ω y) (rd S.D ω z)
  grw [← pair_le_pair_twistedReading S.D ω (y + z) z, norm_twistedReading, show pair (y + z) z = _ from (congrArg (pair · z) (add_comm y z)).trans (pair_add_self z y), Flag.pair_comm z] at x
  exact d2_eq_zero.1 (sq_nonpos_iff _ |>.1 (by linarith))

variable (S) in
theorem IsClass.exists_places {O : Set Z} (h : IsClass O) : ∃ c > 0, ∀ᶠ n in atTop, ∀ z, c ≤ (window S.D 1 (span n)).real {ω | z * (S.T.θ ω)⁻¹ ∈ O} := by
  obtain ⟨y, m, e⟩ := h.exists_mem (-2⁻¹)
  obtain ⟨f, a, b, c, d⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := y⁻¹))
    (h.isOpen.inv.inter ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos)).isClosed_compl (by norm_num [m, e])
  have p : 0 < ∫ ζ, f ζ := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun _ => (d _).1) (x := y⁻¹) (by simp [a rfl])
  refine ⟨_, half_pos p, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (x := 4) (by norm_num))).eventually (eventually_comap.1
    ((S.T.tendsto_total (.of_continuous f.continuous c) (.of_forall fun _ => f.continuousAt _)).eventually (le_mem_nhds (half_lt_self p))))] with n k z
  have u : MeasurableSet {ω | z * (S.T.θ ω)⁻¹ ∈ O} := h.isOpen.measurableSet.preimage (by fun_prop)
  have key (ω) (n' : f (S.T.θ ω * (z * Z.real (span n - Z.pos z))⁻¹) ≠ 0) : z * (S.T.θ ω)⁻¹ ∈ O ∧ log ω.1 ∈ Ico (span n) (span n + 1) := by
    obtain ⟨v, w⟩ := not_not.1 (mt (b ·) n')
    rw [Set.mem_inv, mul_inv_rev, inv_inv, mul_assoc, Z.real_comm, ← mul_assoc, h.flow] at v
    simp only [mem_preimage, Z.pos_mul, Z.pos_inv, Z.pos_real, S.T.pos_θ] at w
    exact ⟨v, by linarith [w.1], by linarith [w.2]⟩
  refine (k (z * Z.real (span n - Z.pos z)) (by simp [span])).trans ?_
  rw [Frobenius.total, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω : PrimePlace L | log ω.1 ∈ Ico (span n) (span n + 1)})
    fun ω => not_imp_comm.1 fun n => (key ω n).2, ← window_eq_restrict, ← integral_indicator_one u]
  exact integral_mono_of_nonneg (.of_forall fun _ => (d _).1) ((integrable_const _).indicator u)
    (.of_forall fun ω => le_indicator_apply (fun _ => (d _).2) fun n => (not_not.1 (mt (key ω · |>.1) n)).le)

variable (K) in
def word (n : ℕ) (σ : GalQ) (b : Fin K.s → ℝ) : Word K n := fun v => top _ (number (K.adic σ) b v)

theorem word_le (m n : ℕ) : (2 * m + 1) * n ≤ (4 * m + 1) * n := by gcongr; norm_num

theorem uniform_word (n σ b) : Uniform (word K n σ b) := uniform_top (K.primitive σ) b (word_le ..)

theorem pow_le_span {p : Nat.Primes} {n} (l : log p < span n + 1) (m : ℕ) : ((p.1 ^ m : ℕ) : ℝ) ≤ exp m * 2 ^ (2 * m * n) := by
  grw [Nat.cast_pow, le_exp_of_log_le l.le, ← exp_nat_mul, mul_add_one, exp_add, exp_span, mul_comm]

theorem pow_div_le {p : Nat.Primes} {n} (l : log p < span n + 1) (m : ℕ) : ((p.1 ^ m : ℕ) : ℝ) / 2 ^ ((2 * m + 1) * n) ≤ exp m / 2 ^ n := by
  grw [pow_le_span l, add_one_mul, pow_add]; exact le_of_eq (by field_simp)

theorem CoverModelData.twistedMark_push_integer_shift (X : CoverModelData K) (P A) {ε : ℝ} (q : 0 < ε) : ∀ᶠ n in atTop, ∀ {p θ z b} {k : K.Ω n → ℕ}, S.T.InClass p θ →
    log p ∈ Ico (span n) (span n + 1) → 0 ≤ Z.pos z → ‖b - K.real z⁻¹‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹ → Moves P A (2 ^ (2 * K.m * n)) (z * θ⁻¹) k →
      -ε ≤ pair (X.mark n (p.1 ^ K.m : ℕ) (word K n (S.T.galois z⁻¹) b)) (scaled n ((X.M n).neg k)) := by
  have C := X.nonneg
  obtain ⟨u, one, u₁, u₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (K.s * X.C * ‖P.real 1‖ * exp K.m)).and
    (eventually_ge_atTop ((X.C + 1) * exp K.m)))).exists
  obtain ⟨A', g⟩ := exists_given_le P A one le_rfl
  have big := (tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (x := 4) (by norm_num))).eventually
    (eventually_all_finite (eventually_cofinite.1 P.inv) |>.2 fun q _ => eventually_gt_atTop (log q))
  filter_upwards [blind_eventually_neg_le_pair_scaled S.G 1 (1 + A') q, g, big, tendsto_root.eventually_ge_atTop (logb 2 (2 * (2 * exp K.m + 2) + 5))]
    with n blind g big root p θ z b k i m pos near mv
  obtain ⟨f, int⟩ := of_not_not (mt (big p) m.1.not_gt) θ i
  have N : (4 * K.m + 1) * n - n = 2 * K.m * n + 2 * K.m * n := Nat.sub_eq_of_eq_add (by ring)
  have e := int (z * θ⁻¹)
  simp only [inv_mul_cancel_right, ← Nat.cast_pow] at e
  refine blind _ (ent_lead_le ..) ((given_triangle ..).trans ((add_le_add ((given_top (number (K.adic (S.T.galois z⁻¹)) b) (Nat.le_mul_of_pos_left _ (by simp))
    (word_le ..) (exp_pos _).le (pow_div_le m.2 _)).trans root) (g mv e.1 e.2 near ?_ ?_)).trans (one_add_mul ..).ge))
  · grw [N, ← (int 1).2, abs_mul, X.abs_le P _ le_rfl (by simp [Packets.pos_of_inClass i, log_natCast_nonneg]), ← Nat.cast_pow, Nat.abs_cast,
      pow_le_span m.2, ← u₁, pow_add, mul_zero, zero_mul]
    linarith
  · grw [N, pow_le_span m.2, X.size, max_eq_right (by simpa), ← u₂, ← pow_le_pow_right₀ one_le_two (Nat.le_add_right (2 * K.m * n) _)]
    simp only [mul_zero, zero_mul, exp_zero]; linarith

namespace IsTwist
variable {Ξ : ∀ n, Word K n → L.SubspaceFlag} (h : IsTwist X Ξ)
include h

theorem inW (n σ b) : (Ξ n (word K n σ b)).In S.InGaussianSubspaces := by
  simpa using h.on 1 (U := S.G.sites) (uniform_word n σ b) fun u => by rw [_root_.one_smul]; exact fun t => (const_flag S _ _ n t).2

theorem label {ε : ℝ} (q : 0 < ε) : ∀ᶠ n in atTop, ∀ σ b, -ε ≤ pair (Ξ n (word K n σ b)) (Ξ n (word K n σ 0) + X.twoAdicBitsFlagNoise 0 n) := by
  obtain ⟨B, mod⟩ := h.modest
  obtain ⟨B', mod'⟩ : ∃ B, ∀ n, Modest B (1 - mild n) (X.twoAdicBitsFlagNoise 0 n) := X.modest.imp fun _ h n => (h n _ _).2
  let l : Filter (ℕ × GalQ × (Fin K.s → ℝ)) := comap Prod.fst atTop
  have t : Tendsto Prod.fst l atTop := tendsto_comap
  have cheap {B} {y : _ → L.SubspaceFlag} (k : ∀ i, Modest B (1 - mild i.1) (y i)) : ∀ᶠ i in l, HasSmallHeightModerateMoment i.1 (y i) := (t.eventually (eventually_hasSmallHeightModerateMoment B)).mono fun i h => h _ (k i)
  have a := small_pair S.D t (cheap fun i => mod _ (word K _ i.2.1 i.2.2)) (cheap fun i => (mod _ (word K _ i.2.1 0)).add (mod' _))
  have b := ((small_add S.D t (cheap fun i => mod _ (word K _ i.2.1 0)) (cheap fun i => mod' _)).add (h.fits t fun i => uniform_word _ i.2.1 0)).add
    ((h.fits t fun i => uniform_word _ i.2.1 i.2.2).const_mul (B + B') ((mod 0 0).add (mod' 0)).nonneg)
  obtain ⟨c, c₀, share⟩ := IsClass.exists_places S ⟨isOpen_univ, univ_nonempty, by simp⟩
  filter_upwards [eventually_comap.1 (exists_of_mostly ((a.add b _ (half_pos q)).and places_mem) c₀ ((t.eventually share).mono fun _ h => h 1)),
    blind_eventually_neg_le_pair_scaled S.G 1 1 (half_pos q), tendsto_root.eventually_ge_atTop (logb 2 (2 * (4 * exp K.m + 2) + 5))] with n k blind root σ b
  obtain ⟨ω, -, k, ⟨-, m⟩, -⟩ := k (n, σ, b) rfl
  dsimp only at k m
  have g := given_label (number (K.adic σ) 0) (Nat.le_mul_of_pos_left n (by simp)) (word_le K.m n) (exp_pos _).le (pow_div_le m _) Prod.snd
    fun v => ⌊∑ i, b i * (v i).val⌋
  have e (v : K.Ω n) : number (K.adic σ) 0 v - ⌊∑ i, b i * (v.2 i).val⌋ = number (K.adic σ) b v := by simp [number]
  simp only [e] at g
  have u : -(ε / 2) ≤ pair (X.mark n (ω.1.1 ^ K.m : ℕ) (word K n σ b)) (X.mark n (ω.1.1 ^ K.m : ℕ) (word K n σ 0) + X.twoAdicBitsFlagNoise 0 n) := by
    refine (blind (X.M n) (ent_lead_le ..) (g.trans (by rwa [one_mul]))).trans_eq (congrArg _ ?_)
    rw [X.noise_level_zero_eq_scaled_neg_snd, CoverModelData.mark, ← scaled_add, Model.flag_add_neg, Model.flag_add_of_info, ← (X.M n).neg_const (), ← Model.neg_add_flag, Model.flag_const, add_zero]
    · rfl
    · exact le_antisymm ((info_mono (fun _ _ e => by simp only [word, e]) .rfl).trans (info_number (K.primitive σ) 0).le) (info_nonneg ..)
  replace u := (u.trans (pair_le_pair_twistedReading S.D ω ..)).trans (pair_le_add _ _ (rd S.D ω (Ξ n (word K n σ 0) + X.twoAdicBitsFlagNoise 0 n)))
  have v := pair_le_add (rd S.D ω (Ξ n (word K n σ 0) + X.twoAdicBitsFlagNoise 0 n)) (rd S.D ω (X.mark n (ω.1.1 ^ K.m : ℕ) (word K n σ b))) (rd S.D ω (Ξ n (word K n σ b)))
  grw [norm_twistedReading, mul_le_of_le_one_right (d2_nonneg ..) (X.norm_mark ..), twistedReading_add (y := X.mark ..) (z := X.twoAdicBitsFlagNoise ..) (const_flag S _ _ n) (const_neg S _ _ n), d2_comm,
    d2_triangle _ (rd S.D ω (Ξ n (word K n σ 0)) + rd S.D ω (X.twoAdicBitsFlagNoise 0 n)), d2_add_le] at u
  grw [norm_twistedReading, mul_le_mul_of_nonneg_left ((mod ..).add (mod' n)).norm (d2_nonneg ..), d2_comm] at v
  simp only [Flag.pair_comm (rd S.D ω (_ + _))] at v; linarith

variable [S.Laws] (Y : Three X) {b : ℕ → Z → Fin K.s → ℝ} (near : ∀ n z, |Z.pos z| ≤ 1 → ‖b n z - K.real z⁻¹‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹)
include near

theorem unmoved {c : ℝ} (p : 0 ≤ c) :
    X.IsPushInvariant (fun n => 2 ^ (2 * K.m * n)) fun x => avg S Y.first mild x + c • Ξ x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2)) := by
  obtain ⟨B, mod⟩ := Y.b.bounded
  obtain ⟨B', mod'⟩ := h.modest
  have t : Tendsto Prod.fst (most (Z := Z) 0) atTop := tendsto_mostly
  have cheap {B} {y : ℕ × Z → L.SubspaceFlag} (k : ∀ᶠ i in most 0, Modest B (1 - mild i.1) (y i)) : ∀ᶠ i in most 0, HasSmallHeightModerateMoment i.1 (y i) :=
    ((t.eventually (eventually_hasSmallHeightModerateMoment B)).and k).mono fun i h => h.1 _ h.2
  have m₁ : ∀ᶠ x in most 0, Modest B (1 - mild x.1) (avg S Y.first mild x) := most_mem.mono fun x m => (mod ..).mono (by simpa using m.2.le)
  have m₂ (x : ℕ × Z) := (mod' x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2))).smul p
  have m := m₁.mono fun x h => h.add (m₂ x)
  have d := (small_add S.D t (cheap m₁) (cheap (.of_forall m₂))).add (((Y.near.comp tendsto_mostly).add (Y.b.agree fun n => by linarith [sqrt_nonneg n])).add
    ((h.fits t fun x => uniform_word _ (S.T.galois x.2⁻¹) (b x.1 x.2)).const_mul c))
  obtain ⟨C, size⟩ := X.modest
  refine ⟨B + c * B', fun ε q R R' ⟨g, g', P, A, O, cl, mv⟩ => .of_forall (e := fun δ => δ + (δ + c * δ) + δ * C) fun δ ⟨r, _⟩ => ?_⟩
  obtain ⟨s, s₀, share⟩ := cl.exists_places S
  filter_upwards [exists_of_mostly (((d δ r).and (small_pair S.D t (cheap m) ((t.eventually g').mono fun _ => Good.hasSmallHeightModerateMoment_of_good) δ r)).and places_mem) s₀
    ((t.eventually share).mono fun x h => h x.2), t.eventually ((g.and mv).and ((Y.isLocallyPushInvariant_first P A δ r).and (X.twistedMark_push_integer_shift P A r))), most_mem, m]
    with ⟨n, z⟩ ⟨ω, mem, ⟨d, pr⟩, w, i⟩ ⟨⟨g, mv⟩, isLocallyPushInvariant_of_bound, deaf'⟩ ⟨z₀, z₁⟩ m
  simp only [Pi.zero_apply] at d pr w z₀ z₁ m ⊢
  have pos : |Z.pos (z * (S.T.θ ω)⁻¹) - -span n| ≤ 1 := by simp only [Z.pos_mul, Z.pos_inv, S.T.pos_θ]; clear * - w z₀ z₁; grind
  obtain ⟨k, mv, turn⟩ := mv _ mem (by linarith [le_of_abs_le pos, span_nonneg n])
  have u := (isLocallyPushInvariant_of_bound (strong n) _ k pos mv).trans (pair_le_pair_twistedReading S.D ω ..)
  have v := (deaf' i w z₀ (near n z (abs_le.2 ⟨by linarith only [z₀], by linarith only [z₁]⟩)) mv).trans (pair_le_pair_twistedReading S.D ω ..)
  replace size := (norm_twistedReading S.D ω _).trans_le (size n 0 k).2.norm
  have sum := twistedReading_add g.const (const_neg S (X.M n) k n) ω
  have smul (y : L.SubspaceFlag) : c • rd S.D ω y = rd S.D ω (c • y) := (Flag.map_smul ..).symm
  grw [d2_comm (avg S Y.first strong _), ← l2Dist_twistedReading_le S.D ω (avg S Y.first mild (n, z)), ← d2_triangle, ← d2_smul _ _ p, ← d2_add_add_le, smul, ← d2_triangle] at d
  have norm := (norm_twistedReading S.D ω _).trans_le m.norm
  dsimp only [avg] at u v d turn sum size norm pr ⊢
  generalize scaled n ((X.M n).neg k) = ζ, S.T.avg (Y.first n) (mild n) z + c • Ξ n _ = Q at u v d turn sum size norm pr ⊢
  have e := (le_pair_add_right (rd S.D ω Q) (rd S.D ω (R n)) (rd S.D ω ζ)).trans (pair_le_add _ _ (rd S.D ω (R' n)))
  grw [← sum, mul_le_mul ((l2Dist_twistedReading_le S.D ω ..).trans turn) norm (Flag.norm_nonneg _) q.le, ← pair_le_pair_twistedReading S.D ω Q (R n)] at e
  have f := neg_le_of_abs_le ((abs_pair_sub_le ..).trans (mul_le_mul d size (Flag.norm_nonneg _) r.le))
  grw [← le_pair_add_left, pair_smul_left _ _ p, ← u, ← v] at f
  linarith

theorem contains : Small (most 0) fun x => 1 - pair (avg S Y.first strong x) (Ξ x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2))) := by
  obtain ⟨B, mod⟩ := h.modest
  have u := Y.b.contains root_le_offset (X.noise_norm_sq_le_mul_level_sub (by omega)) (fun _ => (mod ..).norm) fun _ p => (h.unmoved Y near p.1.le).real (by omega)
  have v := Y.near.mul (g := fun x => ‖Ξ x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2))‖) (.of_forall fun _ => ⟨Flag.norm_nonneg _, (mod ..).norm⟩)
  have w : Small (most 0) fun x : ℕ × Z => 1 - pair (Ξ x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2))) (scaled x.1 ((X.M x.1).total 1)) :=
    fun ε p => (tendsto_mostly.eventually (h.total ε p)).mono fun _ k => k _ (uniform_word _ _ _)
  refine ((u.add v).add w).mono fun x => ?_
  linarith [neg_le_of_abs_le (abs_pair_sub_le (avg S Y.first strong x) (avg S Y.first mild x) (Ξ x.1 (word K _ (S.T.galois x.2⁻¹) (b x.1 x.2))))]

end IsTwist
end FiniteCoverTheory.Converse.Boxes
