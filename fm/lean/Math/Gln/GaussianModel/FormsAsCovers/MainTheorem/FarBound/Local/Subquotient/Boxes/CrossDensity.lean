import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BoundedAreaLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CellWords

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open scoped ENNReal NNReal Pointwise

variable {K F P G Arr B : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r k m : ℕ} {D₀ : S.Excess} {f : P → ℝ} {δ : ℝ} {A : Subring F} {s c C : ℝ≥0} {𝒩 L : Set F}
  {Λ : Degrees K F}

variable (Λ A L) in
def Bounded : Prop := ∀ᶠ c in atTop, L ⊆ AddSubgroup.closure ((A : Set F) * Λ.sec c)

theorem bounded_of_acts {x} (h : Acts Λ A x) : Bounded A {x} Λ := by
  obtain m | ⟨⟨c, m⟩, -⟩ := h
  · exact .of_forall fun c => Set.singleton_subset_iff.2 (AddSubgroup.subset_closure ⟨x, m, 1, Λ.one_mem c, mul_one x⟩)
  · exact (eventually_ge_atTop c).mono fun _ l => Set.singleton_subset_iff.2 (AddSubgroup.subset_closure ⟨1, A.one_mem, x, Λ.sec_mono l m, one_mul x⟩)

theorem loss_le {V N} [AddCommGroup N] [Module (Bound.Flat.Values.R V) N] {φ : F →+* Module.End V.R N} {Y Y' Z Z' : Submodule V.R N} {e} (a : Y' ≤ Z') (b : Z' ≤ Z) (c : Z ≤ Y)
    (fin : wordLen A φ Y Y' ≠ ∞) (top : length V (times φ A Y) (Y ⊔ times φ A Y') ≤ e) (mid : length V (times φ A Z') (Z' ⊔ times φ A Y') ≤ e)
    (pure : length V Y Y' ≤ wordLen A φ Y Y' + e) : length V (Z ⊓ word (length V) φ A Z') Z' ≤ 3 • e := by
  have ker : length V (Y ⊓ times φ A Y') Y' ≤ e + e := ENNReal.le_of_add_le_add_left fin <| by
    nth_rw 1 [wordLen, gauge_split _ (le_times A.one_mem)]
    grw [add_right_comm, ← Gauge.inf_right, inf_eq_right.2 (le_times A.one_mem), top, pure, add_assoc]
  grw [c, Gauge.triangle _ _ (Y ⊓ (Z' ⊔ times φ A Y')), Gauge.inf_inf, Gauge.self, word, Gauge.closure_left, mid, inf_comm, sup_inf_assoc_of_le _ (b.trans c), Gauge.self_sup, inf_comm,
    Gauge.anti_right _ a, ker]
  exact le_of_eq (by ring)

namespace Cross

variable (X : Cross S f)

variable (r D₀ s k m) in
structure Mean : Type 1 where
  B : Sheet S r D₀
  {ι : Type}
  [fintype : Fintype ι]
  {G : ι → P → ℝ}
  {Z Z' : ι → B.Sub}
  piece (i : ι) : X.Piece B k m (G i) (Z i) (Z' i)
  M : ℝ
  pos : 0 < k * (M * (m * B.rows.u))
  card : Fintype.card ι ≤ s * M

attribute [instance] Mean.fintype

variable (r D₀ 𝒩) in
def Kills : Prop := ∀ x ∈ 𝒩, ∀ b m, ∃ j : ℕ, ∀ B : Sheet S r D₀, ∀ G ∈ X.flat, X.top B G ≤ (X.bot B b m G).comap (B.φ (x ^ j))

variable {X}

namespace Mean

variable (W : X.Mean r k m D₀ s)

def scale : ℝ≥0 := (k * (W.M * (m * W.B.rows.u)))⁻¹.toNNReal

theorem scale_ne : W.scale ≠ 0 := (Real.toNNReal_pos.2 (inv_pos.2 W.pos)).ne'

def lat : Lat X.degrees := .mean W.scale (W.piece · |>.on)

theorem sum_le {a : W.ι → ℝ≥0∞} (p : 0 ≤ δ) (h : ∀ i, a i ≤ .ofReal (δ * (k * (m * W.B.rows.u)))) : W.scale * ∑ i, a i ≤ .ofReal (s * δ) := by
  have := W.B.rows.pos
  grw [Finset.sum_le_card_nsmul _ _ _ fun i _ => h i, ← ENNReal.ofReal_nsmul]
  refine (ENNReal.ofReal_mul (inv_pos.2 W.pos).le).ge.trans (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ W.pos).2 ?_))
  grw [Finset.card_univ, nsmul_eq_mul, W.card]; exact le_of_eq (by ring)

theorem type_eq (t : X.degrees.IsTame A) {x : G → F} (acts : ∀ g, Acts X.degrees A (x g)) :
    (W.lat.ops t x).type = (k * (W.M * (m * W.B.rows.u)))⁻¹ • (Ops.pi fun i => (W.piece i).on.lat.ops t x).type :=
  (Lat.type_mean _ W.scale_ne t acts).trans (congrArg (· • _) (Real.coe_toNNReal _ (inv_pos.2 W.pos).le))

theorem kills {x} (h : ∀ G ∈ X.flat, X.top W.B G ≤ (X.bot W.B k m G).comap (W.B.φ x)) : W.lat.hi ≤ W.lat.lo.comap (W.lat.φ x) := fun _ mem i t =>
  (W.piece i).lo (h _ (W.piece i).flat ((W.piece i).hi ((W.piece i).hi_on.le ((Lat.hi_mean _).le mem i t))))

end Mean

variable (X r D₀ s) in
def means : Filter (Lat X.degrees) := atTop.bind fun k => 𝓟 {P | ∃ m ≥ k, ∃ W : X.Mean r k m D₀ s, W.lat = P}

theorem eventually_means {p : _ → Prop} : (∀ᶠ P in X.means r D₀ s, p P) ↔ ∀ᶠ k in atTop, ∀ m ≥ k, ∀ W : X.Mean r k m D₀ s, p W.lat :=
  eventually_bind.trans (eventually_congr (.of_forall fun _ => ⟨fun h m l W => h ⟨m, l, W, rfl⟩, fun h _ ⟨m, l, W, e⟩ => e ▸ h m l W⟩))

variable (X r D₀) in
theorem exists_deep : ∃ a : ℝ≥0, ∀ s ⦃𝒩 𝓐⦄, X.Kills r D₀ 𝒩 → (∀ A ∈ 𝓐, X.degrees.IsTame (A : Subring F)) → X.means r D₀ s ≤ Lat.deep X.degrees 𝓐 𝒩 (s * a) := by
  obtain ⟨a, a0, size⟩ := X.exists_thin r D₀
  lift a to ℝ≥0 using a0
  refine ⟨a, fun s 𝒩 𝓐 kills tame => ?_⟩
  have bound : ∀ᶠ P : Lat X.degrees in X.means r D₀ s, length _ (P.row 0) ⊥ ≤ (s * a : ℝ≥0) ∧ P.Nil 𝒩 := eventually_means.2 <| (eventually_ge_atTop 1).mono fun k one m l W =>
    ⟨(Gauge.anti_right _ (Lat.box_bot (V := W.B.V)).le).trans <| (Lat.length_pi ..).trans_le <| (W.sum_le a.coe_nonneg fun i => (Gauge.mono_left _ inf_le_left).trans
      (size (X.thin W.B.rows.bundle (W.piece i).flat) one l)).trans_eq (ENNReal.ofReal_coe_nnreal (p := s * a)), fun x i => (kills x i k m).imp fun _ h => W.kills (h _)⟩
  have small {g : Lat X.degrees → ℝ≥0∞} (h : ∀ δ > 0, ∀ᶠ k in atTop, ∀ m ≥ k, ∀ W : X.Mean r k m D₀ s, g W.lat ≤ .ofReal (s * δ)) : Tendsto g (X.means r D₀ s) (nhds 0) :=
    ENNReal.tendsto_nhds_zero.2 fun e p => by
      obtain ⟨ε, -, p, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
      obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 p) s
      exact eventually_means.2 ((h δ q).mono fun k h m l W => (h m l W).trans ((ENNReal.ofReal_le_ofReal small.le).trans lt.le))
  refine (Lat.tendsto_deep (P := id) tame).2 ⟨⟨⟨_, bound.mono fun _ => And.left⟩, fun n => small fun δ p => ?_, tame, fun A mem => small fun δ p => ?_⟩, bound⟩
  · filter_upwards [X.eventually_edge r D₀ n p] with k edge m l W
    refine (Lat.length_pi ..).trans_le (W.sum_le p.le fun i => (Gauge.inf_inf ..).trans ?_)
    rw [Gauge.self, add_zero]
    exact edge (X.thin W.B.rows.bundle (W.piece i).flat) l
  have third : 0 < δ / 3 := by positivity
  filter_upwards [eventually_fills r D₀ (tame A mem) third, X.eventually_box (r := r) (D₀ := D₀) third] with k fills box m l W
  refine (Lat.loss_mean _ W.scale_ne).trans (W.sum_le p.le fun i => ?_)
  have h := W.piece i
  have w : X.Piece W.B k m _ _ _ := whole h.flat
  have := W.B.rows.pos
  rw [h.hi_on, show δ * (k * (m * W.B.rows.u)) = 3 • (δ / 3 * (k * (m * W.B.rows.u))) by ring, ENNReal.ofReal_nsmul]
  exact loss_le h.lo h.le h.hi (w.finite (tame A mem)).2 (fills l w) (fills l ⟨h.flat, le_rfl, h.lo, h.le.trans h.hi, h.stable.2, w.stable.2⟩) <|
    (box m l W.B.rows.bundle _ h.flat).trans (le_trans (le_of_eq (congrArg _ (by ring))) (ENNReal.ofReal_add_le.trans
      (add_le_add_left (X.area_le (b := k) (m := m) W.B.rows.bundle (tame A mem) A.one_mem h.flat) _)))

end Cross

namespace Reference

variable (ρ : Reference S r D₀)

abbrev sheet : Sheet S r D₀ := ⟨ρ.free.values, ρ.free.N, ρ.free.φ, { ρ.rows with
  large m := (ρ.rows.large m).trans (congrArg (fun G : Gauge ρ.free.R => G (ρ.rows.row _) ⊥) ρ.eq).ge
  small m := (congrArg (fun G : Gauge ρ.free.R => G (ρ.rows.row _) ⊥) ρ.eq).trans_le (ρ.rows.small m) }⟩

def density (u : ℝ) (q : ρ.sheet.Sub → ρ.sheet.Sub → ℝ) : ℝ :=
  (atTop.liminf fun k : ℕ => atTop.liminf fun n : ℕ => q (ρ.cross.top ρ.sheet 0) (ρ.cross.bot ρ.sheet k n 0) / (k * n)) / u

theorem liminf_near {g : ℕ → ℝ} {a} (h : ∀ᶠ n in atTop, g n ∈ Set.Icc 0 a) (p : 0 < δ) :
    atTop.liminf g ∈ Set.Icc 0 a ∧ (∀ᶠ n in atTop, atTop.liminf g - δ < g n) ∧ ∃ᶠ n in atTop, g n < atTop.liminf g + δ :=
  have below := isBoundedUnder_of_eventually_ge (h.mono fun _ => And.left)
  have above := (isBoundedUnder_of_eventually_le (h.mono fun _ => And.right)).isCoboundedUnder_ge
  ⟨⟨le_liminf_of_le above (h.mono fun _ => And.left), liminf_le_of_frequently_le (h.mono fun _ => And.right).frequently below⟩,
    eventually_lt_of_lt_liminf (sub_lt_self _ p) below, frequently_lt_of_liminf_lt above (lt_add_of_pos_right _ p)⟩

theorem density_near {u q} (t : ρ.cross.degrees.IsTame A) (g : IsGauge ρ.cross.degrees A ρ.sheet.φ C q) (u0 : 0 < u) (p : 0 < δ) :
    letI d (k n : ℕ) := q (ρ.cross.top ρ.sheet 0) (ρ.cross.bot ρ.sheet k n 0) / (k * (n * u))
    (∀ᶠ k in atTop, ∃ᶠ n in atTop, ρ.density u q - δ ≤ d k n) ∧ ∃ᶠ k in atTop, ∃ᶠ n in atTop, d k n ≤ ρ.density u q + δ := by
  have all : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, q (ρ.cross.top ρ.sheet 0) (ρ.cross.bot ρ.sheet k n 0) / (k * n) ∈ Set.Icc 0 (C * (ρ.cross.width + 2) * ρ.rows.u) := by
    filter_upwards [Cross.eventually_fills r D₀ t one_pos, ρ.cross.eventually_box (r := r) (D₀ := D₀) one_pos, eventually_gt_atTop 0] with k fills box k0
    filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n l n0
    have := ρ.wide; have := ρ.rows.pos
    refine ⟨div_nonneg (g.mem ..).1 (by positivity), (div_le_iff₀ (by positivity)).2 ((g.mem ..).2.trans ((mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (b := 1 * (k * (n * ρ.rows.u)) + (ρ.cross.width + 1) * (k * (n * ρ.rows.u))) (by positivity) ?_) C.coe_nonneg).trans_eq (by field_simp; ring)))⟩
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (Gauge.triangle ..).trans (add_le_add (fills l (Cross.whole (zero_mem _))) ((Gauge.sup_self ..).trans_le
      ((Gauge.anti_right _ (le_times A.one_mem)).trans (box n l ρ.sheet.rows.bundle 0 (zero_mem _)))))
  replace all := all.mono fun _ h => liminf_near h (half_pos (mul_pos p u0))
  obtain ⟨-, lo, hi⟩ := liminf_near (all.mono fun _ => And.left) (half_pos (mul_pos p u0))
  simp only [density, ← mul_assoc, ← div_div _ _ u, div_sub' u0.ne', div_add' _ _ _ u0.ne', div_le_div_iff_of_pos_right u0]
  exact ⟨(lo.and all).mono fun k h => (h.2.2.1.mono fun n l => by linarith [h.1]).frequently, (hi.and_eventually all).mono fun k h => h.2.2.2.mono fun n l => by linarith [h.1]⟩

end Reference

set_option maxHeartbeats 1000000 in
theorem exists_density (pos : 0 < (c : ℝ)) (C : ℝ≥0) (k₀ n₀ : ℕ) {O : Set G} {y} (poly : y ∈ Orders.polys O) : ∃ E : ℝ≥0, ∀ ⦃K F P : Type⦄ [OpField K] [OpField F] [Consts K F] [Serves K F] [Algebra ℚ F]
    ⦃S : Surface K F P⦄ ⦃r D₀ f e Γ γ u⦄ ⦃ρ : Reference S r D₀⦄ ⦃X : Cross S f⦄ ⦃A : Subring F⦄ ⦃L : Layout G Arr B⦄ ⦃x₀ x : G → F⦄ ⦃R₀ R : Rule Arr B⦄ ⦃s : ℝ≥0⦄ ⦃η : ℝ⦄
    ⦃a₀ : _ → ℝ⦄ ⦃a : _ → ℝ⦄ ⦃t₀ : _ → System Arr → ℝ⦄ ⦃t : _ → System Arr → ℝ⦄ (tame₀ : ρ.cross.degrees.IsTame A) (tame : X.degrees.IsTame A),
    ρ.Reaches X Γ (S.dot e f) u → X.Carries Γ e → X.Equation γ → 4 ≤ s ∧ ρ.rows.u ≤ s * u → 0 < η → (∀ g, Acts ρ.cross.degrees A (x₀ g)) → (∀ g, Acts X.degrees A (x g)) →
    O.EqOn x₀ x → (∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x₀ g) (x₀ (L.arr m a))) →
    (∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))) → (∀ᶠ W in ρ.cross.means r D₀ s, R₀.Repeats η c L k₀ n₀ (a₀ W) (t₀ W) (W.ops tame₀ x₀)) →
    (∀ᶠ W in X.means r D₀ s, R.Repeats η c L k₀ n₀ (a W) (t W) (W.ops tame x)) →
    (∀ᶠ k in atTop, ∃ 𝓐, (∀ j ∈ Finset.Ico k₀ (k₀ + n₀), Bounded A (FreeRing.lift x₀ '' FreeRing.map (L.arr j) '' 𝓐) ρ.cross.degrees ∧
      (FreeRing.map (L.arr j) '' 𝓐).EqOn (FreeRing.lift x₀) (FreeRing.lift x)) ∧ ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      ∀ (W₀ : ρ.cross.Mean r k n D₀ s) (W : X.Mean r k m D₀ s), R₀.PreserveApproximateGraphs R 𝓐 C η (a₀ W₀.lat) (a W.lat) (t₀ W₀.lat) (t W.lat)) →
    letI d := ρ.density u (gaugeOf A ρ.sheet.φ R₀ L (.range' k₀ n₀) y x₀); letI q (B : Sheet S r D₀) := gaugeOf A B.φ R L (.range' k₀ n₀) y x
      X.Lower (d - E * η) q ∧ X.Upper (d + E * η) q := by
  obtain ⟨used, inside₀, mem⟩ := Orders.exists_finset poly
  obtain ⟨E, close⟩ := exists_tied (A := Arr) (B := B) pos C k₀ n₀ mem
  refine ⟨E + 2, fun K F P _ _ _ _ _ S r D₀ f e Γ γ u ρ X A L x₀ x R₀ R s η a₀ a t₀ t tame₀ tame reach carries eq big η0 acts₀ acts same comm₀ comm rep₀ rep ties => ?_⟩
  have u0 := reach.pos
  have meet : 0 < S.dot e f := pos_of_mul_pos_left (reach.area ▸ ρ.free.pos) u0.le
  have w0 : 0 ≤ X.width := nonneg_of_mul_nonneg_left (reach.width ▸ mul_nonneg ρ.wide ρ.rows.pos.le) u0
  obtain ⟨δ, δ0, δ1, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ 8 * (X.width + 4) * δ ≤ η :=
    let ⟨δ, p, l⟩ := exists_pos_mul_lt η0 (8 * (X.width + 4)); ⟨min 1 δ, by positivity, min_le_left .., by grw [min_le_right, l]⟩
  let q (x : G → F) (R : Rule Arr B) (B : Sheet S r D₀) := gaugeOf A B.φ R L (.range' k₀ n₀) y x
  have valid {x : G → F} (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))) {Λ : Degrees K F} (W : Lat Λ) (t : Λ.IsTame A) : L.Valid (W.ops t x) :=
    Pair.valid _ fun m g n a => (comm m g n a).map W.φ
  have sum {ι : Type} [Fintype ι] {V} {X : ι → Ops G V} (v : ∀ i, L.Valid (X i)) : L.Valid (.pi X) := fun m g n a => LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (v i m g n a) (x i)
  have value {f k m} {X : Cross S f} (W : X.Mean r k m D₀ s) (t) {x : G → F} (acts : ∀ g, Acts X.degrees A (x g))
      (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))) (R : Rule Arr B) :
      R.gauge L (.range' k₀ n₀) y (W.lat.ops (A := A) t x) = (∑ i, q x R W.B (W.Z i) (W.Z' i)) / (k * (W.M * (m * W.B.rows.u))) := by
    rw [R.gauge_congr (valid comm _ t) (sum fun i => valid comm (W.piece i).on.lat t) (inv_pos.2 W.pos) (W.type_eq t acts), R.gauge_pi fun i => valid comm (W.piece i).on.lat t, inv_mul_eq_div]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => gauge_pair (φ := W.B.φ) R L _ y x (congrArg (word (length W.B.V) W.B.φ A) (W.piece i).hi_on) rfl)
  have key : ∀ᶠ k : ℕ in atTop, ∀ ⦃p : Set ℝ⦄, (∃ᶠ n : ℕ in atTop, ∀ z, |q x₀ R₀ ρ.sheet (ρ.cross.top ρ.sheet 0) (ρ.cross.bot ρ.sheet k n 0) / (k * (n * u)) - z| ≤ E * η → z ∈ p) →
      X.Tiles e k δ A Γ (q x R) p := by
    filter_upwards [reach.eventually_tied tame₀ acts₀ acts δ0 δ1, Cross.eventually_means.1 rep₀, Cross.eventually_means.1 rep, ties, eventually_gt_atTop 0]
      with k tied rep₀ rep ⟨𝓐, bounded, ties⟩ k0 p often
    refine .of_forall fun T => ?_
    have agree : (insert 1 ((⋃ j ∈ Finset.Ico k₀ (k₀ + n₀), FreeRing.map (L.arr j) '' 𝓐) ∪ .of '' used)).EqOn (FreeRing.lift x₀) (FreeRing.lift x) := by
      rintro _ (rfl | m | ⟨g, m, rfl⟩)
      exacts [by simp, let ⟨j, i, m⟩ := Set.mem_iUnion₂.1 m; (bounded j i).2 m, by simpa using same (inside₀ m)]
    replace tied := tied T (Set.mem_insert ..) agree fun d => by
      rw [← agree.image_eq]
      obtain ⟨j, one, arr, sym⟩ := ((bounded_of_acts (Λ := ρ.cross.degrees) (.inl A.one_mem)).and
        (((eventually_all_finset _).2 fun j i => (bounded j i).1).and ((eventually_all_finset used).2 fun g _ => bounded_of_acts (acts₀ g)))).exists
      refine ne_top_of_le_ne_top (ρ.bundle.word_ne tame₀ (add_mem (nsmul_mem ρ.cross.mem d) (nsmul_mem ρ.cross.mem j)) ⊥) (Gauge.mono_left _ (times_le.2 fun z m v i => ?_))
      replace m : z ∈ AddSubgroup.closure ((A : Set F) * ρ.cross.degrees.sec j) := by
        obtain ⟨_, rfl | m | ⟨g, m, rfl⟩, rfl⟩ := m
        exacts [one (by simp), let ⟨j, i, m⟩ := Set.mem_iUnion₂.1 m; arr j i ⟨_, m, rfl⟩, sym g m (by simp)]
      induction m using AddSubgroup.closure_induction with
      | mem _ m => obtain ⟨a, p, b, q, rfl⟩ := m; simpa using mem_times (φ := ρ.free.φ) p (ρ.bundle.mul_row j (mem_times q i))
      | zero => simp
      | add _ _ _ _ a b => simpa using add_mem a b
      | neg _ _ a => simpa using a
    obtain ⟨n, inside, ⟨n', tied⟩, ties, long⟩ := (often.and_eventually (tied.and (ties.and (eventually_ge_atTop k)))).exists
    refine ⟨n', (ties.and (eventually_ge_atTop k)).mono fun m ⟨ties, le⟩ B M ι _ G' Z Z' h => inside _ ?_⟩
    have n0 : 0 < n := by omega
    have m0 : 0 < m := by omega
    have M0 := h.pos; have u1 := ρ.rows.pos; have u2 := B.rows.pos
    have unit : k * (u / ρ.rows.u * (n * ρ.rows.u)) = k * (n * u) := by field_simp
    let W₀ : ρ.cross.Mean r k n D₀ s := ⟨ρ.sheet, fun _ : Unit => Cross.whole (zero_mem _), u / ρ.rows.u, unit.trans_gt (by positivity),
      by simpa [← mul_div_assoc, one_le_div u1] using big.2⟩
    let W : X.Mean r k m D₀ s := ⟨B, h.cell, M, by positivity, h.card.trans (by gcongr; exact big.1)⟩
    obtain ⟨_, Y, Y', U, like, like', tie⟩ := tied (Q₀ := (W₀.piece ()).on.lat.pair tame₀) (congrArg (word (length ρ.free.values) ρ.free.φ A) (W₀.piece ()).hi_on) rfl (φ := B.φ) (Z := Z) (Z' := Z')
      (Q := fun i => (h.cell i).on.lat.pair tame) (a := M * (m * B.rows.u)) (by positivity) (fun i => ⟨congrArg (word (length B.V) B.φ A) (h.cell i).hi_on, rfl, (h.cell i).le, fun _ _ m => (h.cell i).stable.1 m,
        fun _ _ m => (h.cell i).stable.2 m, fun _ l _ mem => (Submodule.map_mono (h.cell i).hi).trans ((X.map_le_lo B.rows.bundle m _ l mem).trans (h.cell i).lo)⟩) h.cones
      ((Finset.sum_le_sum fun i _ => (Gauge.closure_left ..).trans_le (Gauge.mono _ (times_mono le_rfl (h.cell i).hi_on.le) (sup_le_sup_left (Gauge.le_closure ..) _))).trans h.fills) <| by
        have full := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun i _ => ((h.cell i).finite tame).2)).1 h.full
        rw [ENNReal.toReal_sum fun i _ => ((h.cell i).finite tame).2] at full
        refine le_trans (by gcongr; linarith) (full.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [← len_wordPair ((h.cell i).finite tame).2, Pair.eq_of (P := (h.cell i).on.lat.pair tame) (Q := wordPair ((h.cell i).finite tame).2) (congrArg (word (length B.V) B.φ A) (h.cell i).hi_on) rfl]
    have scaled := Layout.Tied.smul (L := L) ⟨_, Y, Y', U, (valid comm₀ (W₀.piece ()).on.lat tame₀).like like, (sum fun i => valid comm (h.cell i).on.lat tame).like like', like.type, like'.type,
      tie.mono (η := k * (n * u) * η) (Set.subset_insert ..) (by linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ k * (n * u) by positivity)])⟩ (k * (n * u))⁻¹.toNNReal
    rw [Real.coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ (by positivity), one_smul, smul_smul,
      show (k * (n * u))⁻¹ * (n * u / (M * (m * B.rows.u))) = (k * (M * (m * B.rows.u)))⁻¹ by field_simp] at scaled
    have := close (𝓐 := 𝓐) (valid comm₀ W₀.lat tame₀) (valid comm W.lat tame) one_pos (rep₀ n long W₀) ((div_one η).symm ▸ rep m le W) (by rw [one_mul, one_smul]; exact ties W₀ W)
      (by rw [one_smul, W₀.type_eq tame₀ acts₀, W.type_eq tame acts, Ops.type_pi, Fintype.sum_unique (ι := Unit), show k * (W₀.M * (n * W₀.B.rows.u)) = _ from unit]; exact scaled)
    rwa [one_mul, value W₀ tame₀ acts₀ comm₀, value W tame acts comm, Fintype.sum_unique (ι := Unit), show k * (W₀.M * (n * W₀.B.rows.u)) = _ from unit] at this
  obtain ⟨lo, hi⟩ := ρ.density_near tame₀ (isGauge R₀ (.range' k₀ n₀) y acts₀ comm₀) u0 η0
  have gauge (B : Sheet S r D₀) := isGauge (φ := B.φ) R (.range' k₀ n₀) y acts comm
  refine ⟨Cross.lower tame carries meet δ0 gauge eq ((lo.and key).mono fun k h => h.2 (h.1.mono fun n l z m => ?_)), ?_⟩
  · rw [Set.mem_Ici]; push_cast; linarith [(abs_le.1 m).2]
  rw [← sub_add_cancel (_ + _) η]
  refine Cross.upper tame carries meet δ0 gauge ((hi.and_eventually key).mono fun k h => h.2 (h.1.mono fun n l z m => ?_)) η0
  rw [Set.mem_Iic]; push_cast; linarith [(abs_le.1 m).1]

end FormsAsCovers.Summit.Far.Boxes
