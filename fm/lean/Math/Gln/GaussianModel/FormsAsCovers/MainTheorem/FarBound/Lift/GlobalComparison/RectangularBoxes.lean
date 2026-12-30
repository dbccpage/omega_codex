import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.PointGauges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.TileConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.WideLetters

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Boxes (Surface Cross Sheet)
open scoped ENNReal NNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {D₀ : S.Excess} {f : P → ℝ} {r M k n : ℕ} (X : Cross S f) (B : Sheet S r D₀) {A : Subring F} {ε : ℝ}

section
attribute [local irreducible] length

abbrev rectangle (k n : ℕ) : Lat X.degrees where
  V := B.V
  N := B.N
  φ := B.φ
  row i := B.rows.row (((r + 1) ^ 2 * (k + n + 1) + i) • X.A)
  finite _ := B.rows.bundle.ne_top (nsmul_mem X.mem _) le_rfl _
  keeps s i := B.rows.bundle.congr (by module) (B.rows.keeps _ (nsmul_mem X.mem _) s ⟨_, i, rfl⟩)
  lo := X.bot B k n 0
  stable s _ i := X.keeps_lo B.rows.bundle s ⟨_, i, rfl⟩
  le := (X.lo_le _).trans (iSup_mono fun _ => B.rows.mono ((zero_add _).trans_le (nsmul_le_nsmul_left X.nonneg (by nlinarith [Nat.zero_le ((r + 1) ^ 2 * (k + n + 1))]))))
  onto i := Gauge.eq_zero _ ((B.rows.bundle.row_le_loc X.toChart _ (zero_add _).ge).trans
    (Cross.Spans.down B.rows.bundle (by simp [Cross.Spans]) _ (nsmul_nonneg X.nonneg _) (zero_add _).ge))

theorem hi_rectangle : (rectangle X B k n).hi = X.top B 0 := (iSup_le fun _ => B.rows.bundle.row_le_loc X.toChart _ (zero_add _).ge).antisymm <|
  iSup_mono fun _ => B.rows.mono ((zero_add _).trans_le (nsmul_le_nsmul_left X.nonneg (by nlinarith [Nat.zero_le ((r + 1) ^ 2 * (k + n + 1))])))

variable [Serves K F] [Algebra ℚ F]

set_option maxHeartbeats 800000 in
variable (D₀) in
theorem eventually_roomy (t : X.degrees.IsTame A) (big : 4 * (r + 1) ^ 2 ≤ M) (dot : S.dot X.A X.A ≤ M) (mem : ε ∈ Set.Ioc 0 1) : ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, ∀ (B : Sheet S r D₀) (e : ℝ≥0),
    e = ε * (M ^ 3 * n ^ 2 * B.rows.u) → length B.V ((rectangle X B k n).row 0) ⊥ ≤ .ofReal (M ^ 3 * n ^ 2 * B.rows.u) ∧ (rectangle X B k n).Roomy A (3 * e) (4 * e) := by
  obtain ⟨ε0, ε1⟩ := mem
  lift ε to ℝ≥0 using ε0.le
  obtain ⟨c, tame⟩ := t (1 + ε) (ENNReal.lt_add_right ENNReal.one_ne_top (mod_cast ε0.ne'))
  have late : ∀ᶠ n : ℕ in atTop, ∃ w ≥ c, w ≤ n ∧ (2 * w : ℝ) ≤ ε * n ∧ D₀.lower ((M * n) • X.A) ≤ w * n := by
    filter_upwards [D₀.slow (nsmul_mem X.mem M) (div_pos ε0 four_pos), ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ε0).eventually_ge_atTop (4 * (c + 1))] with n slow long
    have low := Nat.le_ceil (ε * n / 4 : ℝ); have high := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε * n / 4 by positivity); have c0 := c.cast_nonneg (α := ℝ)
    exact ⟨⌈(ε * n / 4 : ℝ)⌉₊, Nat.cast_le (α := ℝ).1 (by linarith), Nat.cast_le (α := ℝ).1 (by linarith [mul_le_of_le_one_left n.cast_nonneg ε1]), by linarith,
      by grw [mul_nsmul, slow, ← low]; linarith⟩
  filter_upwards [eventually_gt_atTop 0, eventually_forall_ge_atTop.2 late, Cross.eventually_box (X := X) (r := r) (D₀ := D₀) ε0] with k lt late box n kn B e eq
  obtain ⟨w, wide, short, large, off⟩ := late n kn; change k ≤ n at kn
  have u0 := B.rows.pos; have M1 : (1 : ℝ) ≤ M := mod_cast Nat.succ_le_of_lt (big.trans_lt' (by positivity))
  have n1 : (1 : ℝ) ≤ n := by norm_cast; omega
  have le : (r + 1) ^ 2 * (k + n + 1) + w ≤ M * n := by
    grw [← big, show k + n + 1 ≤ 3 * n by omega, show w ≤ n by omega]; nlinarith only [Nat.one_le_pow 2 _ r.succ_pos]
  have under := (Cross.Under.chart (X := X) _).mono le
  have more (i) (l : i ≤ 3) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M1 l) (by positivity : (0 : ℝ) ≤ w * n)
  have less := mul_le_mul_of_nonneg_left large (by positivity : (0 : ℝ) ≤ M ^ 3 * n)
  have gap : length B.V ((rectangle X B k n).row w) ((rectangle X B k n).row 0) ≤ e := by
    refine (under.gap_le B.rows.bundle off (nsmul_mem X.mem _) (nsmul_le_nsmul_left X.nonneg (by omega))).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, eq, ← mul_assoc (ε : ℝ)]; gcongr
    generalize (r + 1) ^ 2 * (k + n + 1) = b at under ⊢
    have := (Cross.Under.chart (X := X) w).dot_le under dot
    simp only [← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul] at this ⊢; push_cast at this ⊢
    linarith only [this, less, more 0 (by simp), more 2 (by simp), mul_nonneg (sq_nonneg (w : ℝ)) (S.nonneg X.mem X.mem)]
  have size : length B.V ((rectangle X B k n).row 0) ⊥ ≤ .ofReal (M ^ 3 * n ^ 2 * B.rows.u) := by
    refine (Gauge.mono_left _ ((rectangle X B k n).mono w.zero_le)).trans ((under.size_le B.rows.bundle off).trans ?_)
    gcongr
    have := under.dot_le under dot
    grw [ε1] at less
    rw [Nat.cast_mul] at this; linarith only [this, less, more 0 (by simp)]
  have room : (rectangle X B k n).HasRoom A (3 * e) := ⟨ε, _, e, c, tame, size, (Gauge.mono_left _ ((rectangle X B k n).mono wide)).trans gap, by
    rw [← NNReal.coe_le_coe]; push_cast; grw [Real.coe_toNNReal _ (by positivity), ← eq, ε1]; linarith only⟩
  have area : .ofReal (X.width * (k * (n * B.rows.u))) ≤ length B.V ((rectangle X B k n).span A (rectangle X B k n).hi) ((rectangle X B k n).span A (rectangle X B k n).lo) := by
    simp only [hi_rectangle, Lat.span, word]; rw [mul_left_comm, ← mul_assoc]
    exact (Cross.area_le (b := k) (m := n) B.rows.bundle t A.one_mem X.flat.zero_mem).trans_eq ((Gauge.closure_left ..).trans (Gauge.closure_right ..)).symm
  refine ⟨size, room, ENNReal.le_of_add_le_add_left (pair_ne ((rectangle X B k n).pair t)) ((Lat.length_pair t _).trans_le ?_)⟩
  have whole : length B.V (rectangle X B k n).hi (rectangle X B k n).lo ≤ .ofReal (X.width * (k * (n * B.rows.u))) + e := by
    rw [hi_rectangle, ← ENNReal.ofReal_coe_nnreal]
    refine (box n kn B.rows.bundle 0 X.flat.zero_mem).trans (le_trans (ENNReal.ofReal_le_ofReal ((add_mul ..).trans_le (add_le_add le_rfl ?_))) ENNReal.ofReal_add_le)
    change _ * (_ * (_ * B.rows.u)) ≤ _
    grw [eq, ← M1, kn]; exact le_of_eq (by ring)
  exact (add_le_add (whole.trans (add_le_add area le_rfl)) (room.coker (Lat.between_hi _))).trans_eq ((add_assoc ..).trans (congrArg _ (by push_cast; ring)))

end

variable [Serves K F] [Algebra ℚ F] {I E T : Type} {Q : Set Site} (b : Blocks Q) (part : Fin 3 → Option T) (J : Type)

variable {X} in
abbrev boxOf {A : Type} (L : Letters A I E X.degrees Q) (R : Rule A T) (i j : ℕ) (U : Set (Name K F A J I E)) (y : FreeRing (Words.Sym (Name K F A J I E) F)) (k n : ℕ) : ℝ :=
  Word.box (W := ⟨R, (layout part).levels, .range' i j, y⟩) ((Finset.Ico i (i + j)).sup (L.rings b)) ((L.setup J b part).restrictedSymbolValue (.Ico i (i + j)) U) X B k n

theorem boxOf_eq {A : Type} (L : Letters A I E X.degrees Q) (R : Rule A T) (i j U y) : boxOf B b part J L R i j U y k n = L.gauge (rectangle X B k n) b part J R i j U y := by
  rw [boxOf, Word.box, ← hi_rectangle (k := k) (n := n)]
  exact Word.of_eq _ _ ((rectangle X B k n).pair ((L.setup J b part).rings (.Ico i (i + j))).tame)

open _root_.FormsAsCovers.Summit.Far.Line Lift.Worlds
open Grand.Limit (Divisors)

variable {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' N L : ℕ} [NeZero d'] {Y : Summit.Model P₁ d} {Y' : Summit.Model P₂ d'}
  {g : Line.Product ι Y Y'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} (fits : g.lines.Fits H H') (a : ℕ → ℝ) {C : ℝ} {c : ℝ≥0}

set_option maxHeartbeats 800000 in
variable (κ r D₀) in
theorem exists_box_le (p : HasRounds ι d d' L N C) (pos : 0 ≤ C) (far : (Lift.numbers d').N < L ∧ L ≤ N) (c0 : 0 < (c : ℝ)) (i j : ℕ) (y) : ∃ A : ℝ≥0,
    ∀ ⦃f⦄ ⦃X : Cross S f⦄ ⦃M : ℕ⦄ ⦃ε⦄ (low : Letters (Lift.Sym (Y'.self.all.rich H')) I E X.degrees Q), 4 * (r + 1) ^ 2 ≤ M → S.dot X.A X.A ≤ M → ε ∈ Set.Ioc 0 1 →
      ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, ∀ (B : Sheet S r D₀) (π : Line.Pairing κ I E N L fits X.degrees Q a c ε) (w : κ → T → ℤ) ⦃U⦄, π.low.ring = low.ring →
        (layout part).arrows (.range' i j) ⊆ U → (∀ x ∈ π.𝓓, X.top B 0 ≤ (X.bot B k n 0).comap (B.φ x)) →
          |boxOf B b part J π.low (ruleOf π.near w) i j U y k n - boxOf B b part J π.top (ruleOf π.far w) i j U y k n| ≤ A * (ε * (M ^ 3 * n ^ 2 * B.rows.u)) := by
  obtain ⟨A, main⟩ := Line.Pairing.exists_gauge_le κ fits a b part J p pos far c0 i j y
  refine ⟨A * 10, fun f X M ε low big dot mem => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (Finset.range (i + j)).powerset.insertNone.eventually_all.2 fun o _ => eventually_roomy D₀ X (tame_rings low b o) big dot mem]
    with k k0 all n le B π w U ring sub dead
  have := B.rows.pos; have := mem.1; have := k0.trans_le le; have : 0 < M := big.trans_lt' (by positivity)
  obtain ⟨e, eq⟩ : ∃ e : ℝ≥0, e = ε * (M ^ 3 * n ^ 2 * B.rows.u) := ⟨.mk _ (by positivity), rfl⟩
  have e0 : 0 < e := NNReal.coe_pos.1 (by rw [eq]; positivity)
  rw [boxOf_eq, boxOf_eq, ← eq]
  refine (main π w (M := rectangle X B k n) (e := 10 * e) (by positivity) sub ⟨?_, by simpa only [hi_rectangle] using! dead⟩
    (holdsOnQuotients_of_roomy π.low b (e := 3 * e) (p := 4 * e) (le_of_eq (by ring)) (fun o m => ring ▸ (all o m n le B e eq).2) _ _)).trans_eq (by push_cast; ring)
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (all none (by simp) n le B e eq).1) mem.1.le).trans
    (by push_cast; linarith only [eq, e.coe_nonneg])

end FormsAsCovers.Summit.Far.Cone
