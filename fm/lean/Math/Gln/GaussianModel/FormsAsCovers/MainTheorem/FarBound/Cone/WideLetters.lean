import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.AdditiveGauges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.Bounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GaugeSandwich

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Boxes (Surface Cross Sheet)
open Ser (C)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local irreducible] length

variable {K F P G : Type} [OpField K] [OpField F] [Consts K F] {Λ Θ : Degrees K F} {A 𝔠 : Subring F} {w n a r M : ℕ} {x : G → F} {p q : ℝ}

variable (Λ w) in
def coarse : Degrees K F := ⟨fun c => Λ.sec (c * w), fun _ => Λ.const _, fun a b => add_mul _ _ w ▸ Λ.mul a b, fun g _ _ => Λ.copy g⟩

variable (Λ A 𝔠 w n) in
def IsWide : Prop := ∃ L : Subring F, ∀ (V : Values) (N : Type) [AddCommGroup N] [Module V.R N] (φ : F →+* Module.End V.R N) (Z),
  (times φ 𝔠 Z ≤ Z → word (length V) φ A Z = word (length V) φ L Z) ∧ (IsFull K φ ∅ Z → (∀ c, length V (times φ (Λ.sec (c * w)) Z) ⊥ ≠ ∞) →
    length V (times φ L Z) ⊥ ≤ (1 + (n : ℝ≥0∞)⁻¹) * length V (times φ (Λ.sec w) Z) ⊥)

variable (Λ Θ 𝔠 w) in
structure AreTwists : Prop where
  ring : ∀ x ∈ 𝔠, x ∈ Θ.sec 0 ∧ ∃ c, x ∈ Λ.sec (c * w)
  step (c : ℕ) : Λ.sec (c * w) ⊆ Θ.sec c

theorem span_map {B : Degrees K (Ser F)} (W : Lat B) (Z) : W.span (A.map C.toRingHom) Z = word (length W.V) (W.φ.comp C.toRingHom) A Z := by
  simp only [Lat.span, word, times, Subring.coe_map, iSup_image, RingHom.comp_apply]

theorem times_ne (W : Lat Λ) (Z c) : length W.V (times W.φ (Λ.sec c) (W.row 0 ⊓ Z)) ⊥ ≠ ∞ := ne_top_of_le_ne_top (W.finite _) (Gauge.mono_left _ (times_le.2 fun _ m _ k => W.keeps m k.1))

theorem IsWide.coker_le (h : IsWide Λ A 𝔠 w n) (k : AreTwists Λ Θ 𝔠 w) {W : Lat (degrees (coarse Λ w) Θ)} {Z} (z : W.Between Z) :
    length W.V (W.span (A.map C.toRingHom) Z) (Z ⊔ W.span (A.map C.toRingHom) W.lo) ≤ length W.V (W.row 1) (W.row 0) + (n : ℝ≥0∞)⁻¹ * length W.V (W.row 1) ⊥ := by
  obtain ⟨L, h⟩ := h; replace h := h W.V W.N (W.φ.comp C.toRingHom)
  have coe : ⇑(C (F := F)).toRingHom = C := rfl
  have same {Z} (z : W.Between Z) : W.span (A.map C.toRingHom) Z = W.span (L.map C.toRingHom) Z := by
    rw [span_map, span_map]; refine (h Z).1 (times_le.2 fun x m => ?_)
    obtain ⟨s, c, b⟩ := k.ring x m
    rw [RingHom.comp_apply, coe]; exact z.stable (c := c) ⟨0, c.zero_le, x, ⟨b, s⟩, by rw [pow_zero, one_mul]⟩
  have sub (c) : Λ.sec (c * w) ⊆ (coarse Λ w).sec c ∩ Θ.sec c := fun _ m => ⟨m, k.step c m⟩
  have full : IsFull K (W.φ.comp C.toRingHom) ∅ (W.row 0 ⊓ Z) := fun a l v m => by
    rw [RingHom.comp_apply, show C.toRingHom (emb K F a) = emb K (Ser F) a from rfl]; exact z.isFull 0 a l v m
  have tame := (h _).2 full fun c => ne_top_of_le_ne_top (times_ne W Z c) <| by
    have := tame_cone (G := length W.V) (φ := W.φ) (Z := W.row 0 ⊓ Z) (L := Λ.sec (c * w)) (e := 1) (sub c) (one_mul _).ge
    simpa only [one_mul, times, iSup_image, RingHom.comp_apply, coe] using this
  replace tame := tame_cone (G := length W.V) (φ := W.φ) (L := L) (T := Λ.sec w) (B := coarse Λ w) (S := Θ) (c := 1) (by simpa only [one_mul] using sub 1) tame
  rw [← coe, ← Subring.coe_map] at tame
  rw [same z, same W.between_lo]; exact Cone.coker_le z tame

theorem IsWide.isTightWithSymbols_coneOf_of_areTwists (h : IsWide Λ A 𝔠 w n) (k : AreTwists Λ Θ 𝔠 w) (letters : AreLetters A 𝔠 x) (t : (coarse Λ w).IsTame A) {W : Lat (coarse Λ w)} [Variable W.φ] (n0 : 0 < n)
    (p0 : 0 ≤ p) (gap : length W.V (W.row 1) (W.row 0) ≤ .ofReal p) (size : length W.V (W.row 1) ⊥ ≤ n * .ofReal p)
    (pure : length W.V W.hi W.lo ≤ length W.V (W.span A W.hi) (W.span A W.lo) + .ofReal p) : IsTightWithSymbols (A.map C.toRingHom) (coneOf Θ W n) (4 * (n * p)) (C.toRingHom <| x ·) := by
  have wide := h; obtain ⟨L, h⟩ := h
  have eq : ENNReal.ofReal (4 * (n * p)) = 4 * (n * .ofReal p) := by simp
  have inv (y) : (n : ℝ≥0∞)⁻¹ * (n * y) = y := ENNReal.inv_mul_cancel_left (by positivity) (by simp)
  refine letters.isTightWithSymbols_coneOf_of_tight k.ring (isTame_cone t fun c => ⟨c, fun _ m => ⟨m, k.step c m⟩⟩) ⟨by positivity, (Chain.const Θ n W).length_pure.trans ?_, fun Z z => ?_⟩
  · have same {Z} (z : W.Between Z) : W.span A Z = W.span L Z := (h _ _ W.φ Z).1 (times_le.2 fun x m => (k.ring x m).2.elim fun c => z.stable (c := c))
    have out := Cone.coker_le (A := L) (c := 1) W.between_hi (by simpa only [coarse, one_mul] using (h _ _ W.φ _).2 (W.between_hi.isFull 0) (times_ne W _))
    grw [gap, size, inv, ← same W.between_hi, ← same W.between_lo] at out
    grw [Boxes.gauge_split _ (inf_le_left (b := W.span A W.lo)), sup_of_le_left (show W.lo ≤ W.hi ⊓ W.span A W.lo from le_inf W.le le_word), Gauge.self_inf, (length W.V).triangle (W.span A W.hi) (W.hi ⊔ W.span A W.lo), out,
      Gauge.sup_self, add_right_comm] at pure
    replace pure := ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (pair_ne W.base) (Gauge.anti_right _ le_word)) pure
    refine (sum_le_card_nsmul _ _ _ fun _ _ => pure.trans (le_self_add (b := ENNReal.ofReal p))).trans_eq (by rw [eq, card_range]; ring)
  refine (wide.coker_le k z).trans ?_
  rw [Chain.length_gap, Chain.length_row]; simp only [sum_const, card_range]
  grw [gap, size, mul_smul_comm, inv, eq, show n + 1 ≤ 2 * n by omega]; exact le_of_eq (by ring)

variable {S : Surface K F P} {D₀ : S.Excess} {f : P → ℝ} (X : Cross S f) (B : Sheet S r D₀)

variable (w a) in
def square : Lat (coarse X.degrees (w + 1)) where
  V := B.V
  N := B.N
  φ := B.φ
  row i := B.rows.row (((r + 1) ^ 2 * (a + a + 1) + i * (w + 1)) • X.A)
  finite _ := B.rows.bundle.ne_top (nsmul_mem X.mem _) le_rfl _
  keeps s i := B.rows.bundle.congr (by module) (B.rows.keeps _ (nsmul_mem X.mem _) s ⟨_, i, rfl⟩)
  lo := X.bot B a a 0
  stable s _ i := X.keeps_lo B.rows.bundle s ⟨_, i, rfl⟩
  le := (X.lo_le _).trans (iSup_mono fun _ => B.rows.mono ((zero_add _).trans_le (nsmul_le_nsmul_left X.nonneg (by nlinarith [Nat.zero_le ((r + 1) ^ 2 * (a + a + 1))]))))
  onto i := Gauge.eq_zero _ ((B.rows.bundle.row_le_loc X.toChart _ (zero_add _).ge).trans
    (Cross.Spans.down B.rows.bundle (by simp [Cross.Spans]) _ (nsmul_nonneg X.nonneg _) (zero_add _).ge))

theorem hi_square : (square w a X B).hi = X.top B 0 := (iSup_le fun _ => B.rows.bundle.row_le_loc X.toChart _ (zero_add _).ge).antisymm <|
  iSup_mono fun _ => B.rows.mono ((zero_add _).trans_le (nsmul_le_nsmul_left X.nonneg (by nlinarith [Nat.zero_le ((r + 1) ^ 2 * (a + a + 1))])))

instance [h : Variable B.φ] : Variable (square w a X B).φ := h

variable {X}

theorem tame_coarse (t : X.degrees.IsTame A) : (coarse X.degrees (w + 1)).IsTame A :=
  t.localise fun c => ⟨c, 1, fun _ m => (one_mul _).symm.subst (motive := (· ∈ S.sec _)) (S.mono (nsmul_le_nsmul_left X.nonneg (Nat.le_mul_of_pos_right c w.succ_pos)) m)⟩

theorem IsWide.square [Variable B.φ] (h : IsWide X.degrees A 𝔠 (w + 1) n) (k : AreTwists X.degrees Θ 𝔠 (w + 1)) (letters : AreLetters A 𝔠 x) (t : X.degrees.IsTame A) (n0 : 0 < n)
    (eq : n * (w + 1) = a) (big : 4 * (r + 1) ^ 2 ≤ M) (dot : S.dot X.A X.A ≤ M) (off : D₀.lower ((M * a) • X.A) ≤ (w + 1 : ℕ) * a)
    (box : length B.V (X.top B 0) (X.bot B a a 0) ≤ .ofReal ((X.width + (n : ℝ)⁻¹) * (a * (a * B.rows.u)))) :
    IsTightWithSymbols (A.map C.toRingHom) (coneOf Θ (square w a X B) n) (4 * (n * (2 * M ^ 3 * ((w + 1 : ℕ) * a) * B.rows.u))) (C.toRingHom <| x ·) := by
  have u0 := B.rows.pos; have M1 : (1 : ℝ) ≤ M := mod_cast Nat.succ_le_of_lt (big.trans_lt' (by positivity))
  have le : (r + 1) ^ 2 * (a + a + 1) + 1 * (w + 1) ≤ M * a := by
    have : w + 1 ≤ a := eq ▸ Nat.le_mul_of_pos_left _ n0
    grw [← big]; nlinarith [Nat.one_le_pow 2 _ r.succ_pos]
  have under := (Cross.Under.chart (X := X) _).mono le
  have more (i) (l : i ≤ 3) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M1 l) (by positivity : (0 : ℝ) ≤ (w + 1 : ℕ) * a)
  refine h.isTightWithSymbols_coneOf_of_areTwists k letters (tame_coarse t) n0 (by positivity) ((under.gap_le B.rows.bundle off (nsmul_mem X.mem _) (nsmul_le_nsmul_left X.nonneg (by omega))).trans ?_)
    ((under.size_le B.rows.bundle off).trans ?_) ?_
  · gcongr
    generalize (r + 1) ^ 2 * (a + a + 1) = b, w + 1 = w at *
    have := (Cross.Under.chart (X := X) w).dot_le under dot
    simp only [← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul] at this ⊢; push_cast at this ⊢
    linarith [more 0 (by simp), more 2 (by simp), mul_nonneg (sq_nonneg (w : ℝ)) (S.nonneg X.mem X.mem)]
  · rw [← nsmul_eq_mul n, ← ENNReal.ofReal_nsmul, nsmul_eq_mul n, ← mul_assoc]; gcongr
    have := under.dot_le under dot; have pos : (0 : ℝ) ≤ M ^ 3 * ((w + 1 : ℕ) * a) := by positivity
    have side : (n : ℝ) * (w + 1 : ℕ) = a := mod_cast eq
    rw [Nat.cast_mul] at this; linarith [more 0 (by simp), le_mul_of_one_le_left pos (Nat.one_le_cast.2 n0), congr(M ^ 3 * a * $side)]
  simp only [hi_square, Lat.span, word, Gauge.closure_left, Gauge.closure_right]
  refine box.trans (le_trans ?_ (ENNReal.ofReal_add_le.trans (add_le_add (Cross.area_le (b := a) (m := a) B.rows.bundle t A.one_mem X.flat.zero_mem) le_rfl)))
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_right (more 0 (by simp)) u0.le, (by positivity : (0 : ℝ) ≤ (w + 1 : ℕ) * a * B.rows.u),
    show (n : ℝ)⁻¹ * (a * (a * B.rows.u)) = (w + 1 : ℕ) * a * B.rows.u by rw [← eq, Nat.cast_mul]; field_simp]

end FormsAsCovers.Summit.Far.Cone
