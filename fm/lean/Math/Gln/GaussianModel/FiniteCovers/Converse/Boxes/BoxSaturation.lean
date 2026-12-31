import Gln.GaussianModel.FiniteCovers.Converse.Boxes.InvariantFlags

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (x y z : GaussianFoundations.Flag α)

theorem pair_le_add : pair x y ≤ pair x z + d2 y z * ‖x‖ := by
  simpa only [Flag.pair_comm x] using sub_le_iff_le_add'.1 (le_of_abs_le (abs_pair_sub_le y z x))

theorem two_pair_le [CompleteSpace α] : 2 * pair x z + ‖x + y‖ ^ 2 ≤ 2 * pair x (y + z) + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [le_pair_add_right x y z, Flag.norm_add_sq x y]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass} {X : CoverModelData K}
  {lo hi lo' hi' : ℕ} {o o' t t' ξ Λ₀ : ℕ → ℝ} {m m' : ℕ → Z → L.SubspaceFlag} {c : ℝ}

def CoverModelData.IsLocallyPushInvariant (X : CoverModelData K) (Λ₀ ξ : ℕ → ℝ) (m : ℕ → Z → L.SubspaceFlag) : Prop := ∀ P A, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t z k, |Z.pos z - ξ n| ≤ 1 →
  Moves (K := K) P A (Λ₀ n) z k → -ε ≤ pair (S.T.avg (m n) t z) (scaled n ((X.M n).neg k))

theorem IsBox.isLocallyPushInvariant_of_bound (h : IsBox X lo hi o m) (le : lo ≤ hi) (le' : hi ≤ 4 * K.m + 1) (far : ∀ n : ℕ, √n ≤ ξ n + o n) (pos : ∀ n, 0 ≤ o n ∧ 0 ≤ Λ₀ n)
    (l : ∀ n : ℕ, exp (K.m * o n) ≤ exp (3 * K.m * √n) * 2 ^ (lo * n))
    (l' : ∀ n : ℕ, Λ₀ n * exp (K.m * (ξ n + o n)) ≤ exp (3 * K.m * √n) * 2 ^ (lo * n)) : X.IsLocallyPushInvariant Λ₀ ξ m := fun P A ε p => by
  have C := X.nonneg
  obtain ⟨u, one, u₁, u₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (K.s * X.C * ‖P.real 1‖ * exp (K.m * 2))).and
    (eventually_ge_atTop (X.C * exp (K.m * 1) + 1)))).exists
  obtain ⟨A', g⟩ := exists_given_le P A one (c := 3 * K.m) (by positivity)
  have big := tendsto_root.eventually (eventually_all_finite (eventually_cofinite.1 P.int) |>.2 fun q _ => eventually_gt_atTop (log q + 2))
  filter_upwards [h.blind A' ε p, g, big] with n h g big t z k near mv
  have ⟨z₁, z₂⟩ := abs_le.1 near
  have ⟨p₁, p₂⟩ := pos n
  refine h t z k (by linarith [far n]) fun q θ b i j d => ?_
  have ⟨j₁, j₂⟩ := abs_le.1 j
  have e := Packets.pos_of_inClass i
  have sub : Z.pos (θ * z⁻¹) = Z.pos θ - Z.pos z := by simp [sub_eq_add_neg]
  obtain ⟨f, int⟩ := of_not_not (mt (big q) (by linarith [far n])) θ i
  have N : (4 * K.m + 1) * n - ((4 * K.m + 1) * n - lo * n) = lo * n := Nat.sub_sub_self (by gcongr; omega)
  refine le_trans (given_mono (fun x y _ e => ?_) .rfl) (g (g := 1) (h := (4 * K.m + 1) * n - lo * n) (f := f) mv
    (by simpa only [Nat.cast_one, one_mul] using (int z).1) (by simpa only [Nat.cast_one, one_mul] using (int z).2) d ?_ ?_)
  · obtain ⟨d, rfl⟩ := exists_add_of_le le
    simp only [lead, N, Nat.cast_one, one_mul] at e
    simp only [reading, bits, add_mul lo, pow_add, Nat.mod_mul_right_div_self, e]
  · grw [N, mul_assoc u, ← l', ← (int 1).2, X.abs_le P _ (a := ξ n + o n + 2) (by linarith [far n, sqrt_nonneg n]) (by simp; linarith), ← u₁, mul_add _ _ 2, exp_add]
    linarith
  · grw [N, mul_assoc u, ← l, X.size, max_le (c := o n + 1) (by linarith) (by linarith), ← u₂, mul_add _ (o n), exp_add]
    push_cast; linarith [one_le_exp (mul_nonneg K.m.cast_nonneg p₁)]

theorem IsClass.exists_share {O : Set Z} (h : IsClass O) : ∃ c > 0, ∀ ξ, c ≤ (volume.restrict (unitBand Z ξ)).real O := by
  refine ⟨(volume.restrict (unitBand Z 0)).real O, ENNReal.toReal_pos (ne_of_gt ?_) (by finiteness), fun ξ => ?_⟩
  · obtain ⟨z, m, e⟩ := h.exists_mem 2⁻¹
    rw [Measure.restrict_apply h.isOpen.measurableSet]
    exact ((h.isOpen.inter (isOpen_Ioo.preimage Z.continuous_pos)).measure_pos volume ⟨z, m, by norm_num [e]⟩).trans_le
      (measure_mono (inter_subset_inter_right _ (preimage_mono Ioo_subset_Ico_self)))
  · classical
    simpa only [show ∀ z, O.indicator (1 : Z → ℝ) (z * Z.real ξ) = O.indicator 1 z by simp [indicator_apply, h.flow],
      integral_indicator_one h.isOpen.measurableSet, zero_add, Z.pos_real] using (Box.mean_translate (O.indicator 1) (Z.real ξ) 0).le

variable [S.Laws]

theorem unmoved_add (h : Family S X.q X.H o m) (k : Family S X.q X.H o' m') (d : X.IsLocallyPushInvariant Λ₀ ξ m) (d' : X.IsLocallyPushInvariant Λ₀ ξ m') (low : ∀ n, ξ n ≤ 0)
    (far : ∀ n : ℕ, √n + max (t n) (t' n) ≤ ξ n + min (o n + t n) (o' n + t' n)) (p : c ∈ Ioc 0 1) :
    X.IsPushInvariant Λ₀ fun x => avg S m t x + c • avg S m' t' x := by
  obtain ⟨B, b⟩ := h.bounded
  obtain ⟨B', b'⟩ := k.bounded
  refine ⟨B + c * B', fun ε q R R' ⟨g, g', P, A, O, cl, mv⟩ => .of_forall (e := fun δ => δ + (δ + c * δ)) fun δ r => ?_⟩
  have alike {R : ℕ → L.SubspaceFlag} (g : ∀ᶠ n in atTop, Good S n (R n)) : Alike ξ 0 fun x => pair (avg S m t x + c • avg S m' t' x) (R x.1) := by
    simpa only [avg, S.T.avg_smul (k.marked _) _ _ p.1, add_sub_cancel_right] using
      (h.alike (ξ := ξ) (ξ' := 0) (t := t) (t' := (t' · + log c)) (k.smul (Ioc_subset_Icc_self p)) (g.mono fun _ g => ⟨g.const, g.norm⟩) fun x e =>
        (tendsto_root.eventually_ge_atTop (-2 * log c)).mono fun n l => by
          have a := far n; have b := log_nonpos p.1.le p.2
          have : ξ n ≤ x n := by obtain rfl | rfl := e; exacts [le_rfl, low n]
          clear * - a b l this; grind).1
  obtain ⟨s, s₀, share⟩ := cl.exists_share
  refine (((alike g).sub (alike g')).of_share (b := ε * (B + c * B') + (δ + c * δ)) s₀ (.of_forall fun _ => share _) ?_ δ r.1).mono fun _ l => by
    simp only [Pi.sub_apply] at l; linarith
  filter_upwards [most_mem, tendsto_mostly.eventually (mv.and ((d P A δ r.1).and (d' P A δ r.1)))] with x ⟨l, l'⟩ ⟨mv, d, d'⟩ mem
  obtain ⟨k, mv, near⟩ := mv _ mem (by linarith [low x.1])
  have a : |Z.pos x.2 - ξ x.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have c₀ := p.1.le
  have := (le_pair_add_right (avg S m t x + c • avg S m' t' x) (R x.1) (scaled x.1 ((X.M x.1).neg k))).trans (pair_le_add _ _ (R' x.1))
  grw [← le_pair_add_left _ _ (scaled ..), pair_smul_left _ _ c₀, ← d _ _ k a mv, ← d' _ _ k a mv, mul_le_mul near
    (show ‖avg S m t x + c • avg S m' t' x‖ ≤ B + c * B' by grw [Flag.norm_add_le, Flag.norm_smul _ c₀, (b ..).norm, (b' ..).norm]) (Flag.norm_nonneg _) q.le] at this
  simp only [Pi.sub_apply]; linarith

def CoverModelData.Erases (X : CoverModelData K) (Λ : ℕ → L.SubspaceFlag) (Q : ℕ × Z → L.SubspaceFlag) : Prop := Small (most 0) fun x => pair (Q x) (Λ x.1 + scaled x.1 ((X.M x.1).total 1))

omit [S.Laws]

namespace IsBox
variable {Λ : ℕ → L.SubspaceFlag} (h : IsBox X lo hi o m) (far : ∀ n : ℕ, √n ≤ o n) (size : ∀ n, ‖Λ n‖ ^ 2 ≤ K.s * (hi - lo))
include h far size

theorem opposite (k : X.Erases Λ fun x => avg S m t x + (1 : ℝ) • avg S m t x) : Small (most 0) fun x => ‖avg S m t x + Λ x.1‖ :=
  .of_sq (((Small.add k (h.norm t (by simpa))).add ((h.total t (by simpa)).const_mul 2)).mono fun x => by
    dsimp only; grw [Flag.one_smul, ← le_pair_add_left]; linarith [two_pair_le (avg S m t x) (Λ x.1) (scaled x.1 ((X.M x.1).total 1)), size x.1])

theorem contains {W : ℕ × Z → L.SubspaceFlag} {B : ℝ} (b : ∀ x, ‖W x‖ ≤ B) (k : ∀ c ∈ Ioc (0 : ℝ) 1, X.Erases Λ fun x => avg S m t x + c • W x) :
    Small (most 0) fun x => pair (W x) (scaled x.1 ((X.M x.1).total 1)) - pair (avg S m t x) (W x) := .of_forall (e := fun c => 3 * c + c * B ^ 2) fun c p => by
  have q := pow_pos p.1 2
  have c₀ := p.1.le
  filter_upwards [k c p _ q, h.norm t (ξ := 0) (by simpa) _ q, h.total t (ξ := 0) (by simpa) _ q] with x u v w
  have := two_pair_le (avg S m t x + c • W x) (Λ x.1) (scaled x.1 ((X.M x.1).total 1))
  have n := Flag.norm_nonneg (W x)
  grw [u, ← le_pair_add_left, ← sq_nonneg ‖_ + Λ _‖, Flag.norm_add_sq, pair_smul_left _ _ c₀, pair_smul_right _ _ c₀, Flag.norm_smul _ c₀, b x, size] at this
  exact le_of_mul_le_mul_left (by linarith [sq_nonneg (c * B)]) p.1

end IsBox

namespace CoverModelData
variable (X)

def realNoisePartFlag (n : ℕ) : L.SubspaceFlag := scaled n ((X.M n).neg Prod.fst)

def twoAdicBitsFlagNoise (lo n : ℕ) : L.SubspaceFlag := scaled n ((X.M n).neg (lowPart (lo * n)))

theorem norm_neg_le {n} {α : Type} {k : K.Ω n → α} (p : 0 ≤ c) (l : given id k ≤ c * n) : ‖scaled n ((X.M n).neg k)‖ ^ 2 ≤ c := by
  rw [norm_scaled_sq, Model.norm_neg, sq_sqrt (given_nonneg ..)]; exact div_le_of_le_mul₀ n.cast_nonneg p l

theorem given_fst (n) : given (id : K.Ω n → _) Prod.fst ≤ K.s * (4 * K.m + 1) * n :=
  (given_le_of_carry Prod.snd fun _ _ => Prod.ext).trans ((ent_le_card _).trans_eq (by simp [logb_pow]; ring))

theorem given_low (l : lo ≤ 4 * K.m + 1) (n) : given (id : K.Ω n → _) (lowPart (lo * n)) ≤ K.s * (4 * K.m + 1 - lo) * n := by
  have le : lo * n ≤ (4 * K.m + 1) * n := by gcongr
  refine (given_le_of_carry (fun v j => top ((4 * K.m + 1) * n - lo * n) (v.1 j)) fun x y a b => ?_).trans
    ((ent_le_card _).trans_eq (by simp [logb_pow, le]; ring))
  refine Prod.ext (funext fun j => ZMod.val_injective _ (Nat.ext_div_mod ?_ (congrFun (congrArg Prod.fst a) j))) (Prod.mk.inj a).2
  simpa [lead, Nat.sub_sub_self le] using congrArg ZMod.val (congrFun b j)

theorem norm_realNoisePartFlag (n) : ‖X.realNoisePartFlag n‖ ^ 2 ≤ K.s * ((4 * K.m + 1 : ℕ) - (0 : ℕ)) := (X.norm_neg_le (by positivity) (given_fst n)).trans_eq (by simp)

theorem noise_norm_sq_le_mul_level_sub (l : lo ≤ 4 * K.m + 1) (n) : ‖X.twoAdicBitsFlagNoise lo n‖ ^ 2 ≤ K.s * ((4 * K.m + 1 : ℕ) - lo) :=
  (X.norm_neg_le (mul_nonneg K.s.cast_nonneg (sub_nonneg.2 (mod_cast l))) (given_low l n)).trans_eq (by simp)

theorem noise_level_zero_eq_scaled_neg_snd (n) : X.twoAdicBitsFlagNoise 0 n = scaled n ((X.M n).neg Prod.snd) := 
  congrArg (scaled n) ((X.M n).neg_congr (k := lowPart (0 * n)) (k' := Prod.snd) (by simp [lowPart, Nat.mod_one]))

end CoverModelData

structure Three (X : CoverModelData K) where
  (whole first last : ℕ → Z → L.SubspaceFlag)
  a : IsBox X 0 (4 * K.m + 1) (√·) whole
  b : IsBox X (2 * K.m) (4 * K.m + 1) (fun n => span n + 3 * √n) first
  c : IsBox X 0 (2 * K.m) (√·) last

theorem span_nonneg (n) : 0 ≤ span n := mul_nonneg n.cast_nonneg (log_nonneg (by norm_num))

theorem exp_span (m n : ℕ) : exp (m * span n) = 2 ^ (2 * m * n) := by
  rw [span, ← mul_assoc, ← Nat.cast_mul, exp_nat_mul, exp_log four_pos, mul_assoc, pow_mul 2]; norm_num

theorem root_le_offset (n : ℕ) : √n ≤ span n + 3 * √n := by linarith [span_nonneg n, sqrt_nonneg n]

instance : Nonempty (Three X) := by
  have l (n : ℕ) : span n + 3 * √n ≤ 9 * n := by
    grw [span, log_le_self zero_le_four, sqrt_le_iff.2 ⟨n.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero n⟩]; linarith [n.cast_nonneg (α := ℝ)]
  have l' (n) := (root_le_offset n).trans (l n)
  exact ⟨_, _, _, (X.exists_box l' (by simp) le_rfl).choose_spec, (X.exists_box l (by omega) le_rfl).choose_spec, (X.exists_box l' (by simp) (by omega)).choose_spec⟩

abbrev strong (n : ℕ) : ℝ := -√n - span n

abbrev mild (n : ℕ) : ℝ := √n - span n

namespace Three
variable (Y : Three X)

theorem isLocallyPushInvariant_of_isBox (h : IsBox X 0 hi (√·) m) (le : hi ≤ 4 * K.m + 1) (l : ∀ n, Λ₀ n ∈ Icc 0 1) : X.IsLocallyPushInvariant Λ₀ 0 m := by
  have e (n : ℕ) : exp (K.m * √n) ≤ exp (3 * K.m * √n) := by gcongr; linarith [K.m.cast_nonneg (α := ℝ)]
  exact h.isLocallyPushInvariant_of_bound (by simp) le (by simp) (fun n => ⟨sqrt_nonneg _, (l n).1⟩) (by simpa using e) fun n => by grw [(l n).2]; simpa using e n

theorem exp_offset (m n : ℕ) : exp (m * (span n + 3 * √n)) = exp (3 * m * √n) * 2 ^ (2 * m * n) := by rw [← exp_span, ← exp_add]; ring_nf

theorem isLocallyPushInvariant_first : X.IsLocallyPushInvariant (fun n => 2 ^ (2 * K.m * n)) (-span ·) Y.first :=
  Y.b.isLocallyPushInvariant_of_bound (by omega) le_rfl (fun n => by linarith [sqrt_nonneg n]) (fun n => ⟨(sqrt_nonneg _).trans (root_le_offset n), by positivity⟩)
    (fun _ => (exp_offset ..).le) fun _ => le_of_eq (by ring_nf)

variable [S.Laws]

theorem erases_first (l : ∀ n, t n ∈ Icc (strong n) (mild n)) (p : c ∈ Ioc 0 1) :
    X.Erases (X.twoAdicBitsFlagNoise (2 * K.m)) fun x => avg S Y.first strong x + c • avg S Y.first t x :=
  (unmoved_add Y.b.1 Y.b.1 Y.isLocallyPushInvariant_first Y.isLocallyPushInvariant_first (by simp [span_nonneg]) (fun n => by have := l n; clear * - this; grind) p).real (by omega)

theorem strong_le (n) : strong n ≤ mild n := by simp

theorem near : Small (most 0) fun x => d2 (avg S Y.first strong x) (avg S Y.first mild x) := by
  obtain ⟨B, b⟩ := Y.b.bounded
  have far (n : ℕ) := (root_le_offset n).trans_eq (zero_add _).symm
  have k := Y.b.contains root_le_offset (X.noise_norm_sq_le_mul_level_sub (by omega)) (fun _ => (b ..).norm) fun _ => Y.erases_first fun n => ⟨strong_le n, le_rfl⟩
  exact .of_sq ((((k.add (Y.b.total mild far)).const_mul 2).add ((Y.b.norm strong far).add (Y.b.norm mild far))).mono fun _ => by rw [d2_sq]; linarith)

variable (weak : ∀ n : ℕ, t n ∈ Icc 0 √n)

theorem unmoved_weak (h : IsBox X 0 hi (√·) m) (le : hi ≤ 4 * K.m + 1) (p : c ∈ Ioc 0 1) :
    X.IsPushInvariant (fun n => 2 ^ (0 * n)) fun x => avg S Y.whole t x + c • avg S m t x :=
  unmoved_add Y.a.1 h.1 (isLocallyPushInvariant_of_isBox Y.a le_rfl (by simp)) (isLocallyPushInvariant_of_isBox h le (by simp)) (by simp) (by simp) p

theorem opposite_real (t) : Small (most 0) fun x => ‖avg S Y.whole t x + X.realNoisePartFlag x.1‖ :=
  Y.a.opposite (by simp) X.norm_realNoisePartFlag (Y.unmoved_weak Y.a le_rfl (by simp)).adic

theorem opposite_adic (t) : Small (most 0) fun x => ‖avg S Y.whole t x + X.twoAdicBitsFlagNoise 0 x.1‖ :=
  Y.a.opposite (by simp) (X.noise_norm_sq_le_mul_level_sub (by simp)) ((Y.unmoved_weak Y.a le_rfl (by simp)).real (by simp))

include weak in
theorem sum : Small (most 0) fun x => d2 (avg S Y.whole t x) (avg S Y.first strong x + avg S Y.last t x) := by
  obtain ⟨B, b⟩ := Y.b.bounded
  obtain ⟨B', b'⟩ := Y.c.bounded
  have far (n : ℕ) := (root_le_offset n).trans_eq (zero_add _).symm
  have far' (n : ℕ) : √n ≤ (0 : ℕ → ℝ) n + √n := by simp
  have u := Y.a.contains (t := t) (W := avg S Y.first strong) (by simp) X.norm_realNoisePartFlag (fun _ => (b ..).norm) fun _ p =>
    (unmoved_add (Λ₀ := 0) Y.a.1 Y.b.1 (isLocallyPushInvariant_of_isBox Y.a le_rfl (by simp)) (Y.b.isLocallyPushInvariant_of_bound (by omega) le_rfl far
      (fun n => ⟨(sqrt_nonneg _).trans (root_le_offset n), le_rfl⟩) (fun _ => (exp_offset ..).le) fun _ => (zero_mul _).trans_le (by positivity)) (by simp)
      (fun n => by have := weak n; have s := span_nonneg n; simp only [Pi.zero_apply]; clear * - this s; grind) p).adic
  have v := Y.a.contains (t := t) (by simp) X.norm_realNoisePartFlag (fun _ => (b' ..).norm) fun _ p => (Y.unmoved_weak Y.c (by omega) p).adic
  have w := (Y.b.opposite root_le_offset (X.noise_norm_sq_le_mul_level_sub (by omega)) (Y.erases_first (fun n => ⟨le_rfl, strong_le n⟩) (by simp))).mul
    (g := (‖avg S Y.last t ·‖)) (.of_forall fun _ => ⟨Flag.norm_nonneg _, (b' ..).norm⟩)
  have z : Small (most 0) fun x => -pair (avg S Y.last t x) (X.twoAdicBitsFlagNoise (2 * K.m) x.1) := fun ε p => by
    filter_upwards [tendsto_mostly.eventually (Y.c.blind 0 ε p), most_mem] with x h m
    exact neg_le.1 (h _ _ _ (by linarith [show 0 ≤ Z.pos x.2 from m.1]) fun _ _ _ _ _ _ => (given_eq_zero.2 (bits_factors _ le_rfl)).trans_le (by simp))
  refine .of_sq ((((((u.add (Y.b.total strong far)).add (v.add (Y.c.total t far'))).add (w.add z)).const_mul 2).add
    (((Y.a.norm t far').add (Y.b.norm strong far)).add (Y.c.norm t far'))).mono fun x => ?_)
  have := (le_pair_add_right (avg S Y.last t x) (avg S Y.first strong x) (X.twoAdicBitsFlagNoise (2 * K.m) x.1)).trans (pair_le ..)
  grw [d2_sq, Flag.norm_add_sq, ← le_pair_add_right]; linarith [Flag.pair_comm (avg S Y.last t x) (avg S Y.first strong x)]

end Three
end FiniteCoverTheory.Converse.Boxes
