import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Flow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.VariableExchange
import Gln.GaussianModel.AllRanks.Variety.Ultrapowers

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Summit.Line
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Limit (IsConvex)
open FormsAsCovers.Cover.Model (Independent)
open FormsAsCovers.Near.Line (pt)
open Near.Line (pairVal)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

section
variable {K F G : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [HasPoints K F] [Algebra ℚ K] (R : Rational K F ℚ) {ε : ℝ}

theorem mem_field_line (φ : R.G →ₒ G) {s : Set G} (new : ∀ q, φ (R.x q) ∈ field s) (old : ∀ a, φ (emb F R.G a) ∈ field s) : ∀ a, φ a ∈ field s :=
  have sub := (isSub_field s).comap φ.toRingHom
  R.induction (p := (· ∈ (field s).comap φ.toRingHom)) new old (fun _ _ => add_mem) (fun _ _ => mul_mem) (fun _ => sub.2) sub.1

theorem exists_line_point (Δ : F →ₒ UltraPower F late) : ∃ φ : R.G →ₒ UltraPower R.G late,
    (∀ s, φ (emb F R.G s) = .map late (emb F R.G) (Δ s)) ∧ ∀ q, φ (R.x q) = .diag late (R.x q) :=
  R.exists_hom ((UltraPower.map late (emb F R.G)).comp Δ) ((UltraPower.diag late).toMonoidHom.compAddChar R.x)
    (fun g q => (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ (R.fixed g q))) fun ι _ e inj y c dvd => by
  choose v eq using fun a b => UltraPower.mk_surjective late (Δ (c a b))
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi ‖y‖) (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono fun r l => ?_)
  rw [← Mx.rk_map (φ := Δ.toRingHom) Δ.rank_map c, show c.map Δ.toRingHom = .of fun a b => .mk late (v a b) from Matrix.ext fun a b => (eq a b).symm]
  refine le_of_tendsto (Grand.Variety.tendsto_rk_mk late v) ((Seeds.eventually_dvd (x := fun b ω => ∑ a, R.x (e a) * emb F R.G (v a b ω))
    (fun b => ?_) l).mono fun ω ⟨z, l, h⟩ => (R.independent inj z _ h).trans (by gcongr; exact l.le))
  rw [← Finset.sum_fn, map_sum]
  exact (dvd b).trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => by rw [OpHom.comp_apply, ← eq, UltraPower.map_mk]; exact (map_mul (UltraPower.mk late) ..).symm))

theorem isRatio_line {E : Type} [AddCommGroup E] [Module ℚ E] {d v s} {A : Chart K F E d} (S : Slow R A v) (h : Powers.IsRatio (A.pads K) {s}) :
    Powers.IsRatio S.pads {emb F R.G s} := by
  intro ε p
  obtain ⟨D, poly, h⟩ := h ε p
  have sub (D i) : emb F R.G '' (A.pads K).pad D i ⊆ S.pads.pad (fun G => D (G.comp (.inl E ℚ))) i := by
    rintro _ ⟨_, ⟨_, ⟨φ, m, rfl⟩, b, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨(φ, 0), ⟨⟨m.1, zero_mem _⟩, fun G => m.2 (G.comp (.inl E ℚ))⟩, rfl⟩, _, ⟨b, k, rfl⟩, by simp [monomial]⟩
  have map {A a} (m : a ∈ span Kᵐᵒᵖ A) : emb F R.G a ∈ span Kᵐᵒᵖ (emb F R.G '' A) := map_mem_span (.id _) (emb F R.G).toAddMonoidHom (by simp [R.const]) m
  refine ⟨_, poly.comp (.inl E ℚ), h.mono fun i ⟨σ, m, u, g, y, l, h⟩ => ⟨_, Submodule.span_mono (by rw [image_union]; exact union_subset_union (sub D i) (by simp)) (map m),
    u.map _, g, emb F R.G y, by simpa, forall_eq.2 ?_⟩⟩
  obtain ⟨t, k, dvd⟩ := mem_sup_ideal.1 (h s rfl)
  exact mem_sup_ideal.2 ⟨_, Submodule.span_mono ((image_comm (map_smul _ g)).trans_subset (image_mono (sub (D + D) i))) (map k), by simpa using! map_dvd (emb F R.G) dvd⟩

theorem Under.toField {k L : Type} [OpField k] [OpField L] [Consts k G] [Consts L G] {N M s : Set G} (h : Under L ε N M) (base : ∀ a, emb L G a ∈ field s)
    (sub : M ⊆ field s) : Under k ε N (field s) := let ⟨d, w, u, l, h⟩ := h
  ⟨d, w, u, l, fun a m => (h a m).imp fun _ => .imp_left fun m =>
    subset_span (Submodule.span_induction (p := fun a _ => a ∈ field s) (fun _ => (sub ·)) (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ _ x => mul_mem x (base _)) m)⟩

end

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} (X : Model P d) {ε : ℝ}

abbrev old : X.F →ₒ X.line.F := emb X.F (rational X.k X.F ℚ).G

abbrev new (q : ℚ) : X.line.F := (rational X.k X.F ℚ).x q

set_option allowUnsafeReducibility true in
attribute [local reducible] Model.line

theorem const_compatibility (a) : old X (emb X.k _ a) = emb X.line.k _ a := (rational X.k X.F ℚ).const a

theorem first_line (p) : X.line.first p = X.first p.1 + |p.2| := show Line.box _ 1 (X.lineVal 0 p) = _ by simp [Line.box, Model.first]

theorem scales_line_inclusion : X.Scales X.line (old X) Prod.fst 1 :=
  ⟨one_pos, (⟨·, (const_compatibility X _).symm⟩), X.toLine.weak, fun n => ⟨n, _, X.toLine.maps n, fun p φ => (congrFun (X.toLine.val n φ) p).trans (one_mul _).symm⟩⟩

theorem tendsto_image_line_systems : Tendsto (old X '' ·) (X.systems 0) (X.line.systems 0) :=
  (scales_line_inclusion X).systems (Limit.Divisors.unit_mem (zero_mem _)) (Limit.Divisors.unit_mem (zero_mem _)) (by simp)

theorem eventually_near_section_fraction {K : Type} [OpField K] [Consts K X.line.F] (const : range (emb X.line.k _) ⊆ range (emb K X.line.F)) (unit : ∀ q, new X q ∈ range (emb K _))
    {D Q R T} (q : X.line.Near D Q) (r : X.line.Near R T) (big : 0 < X.line.vol R) (p : 0 < ε) : ∀ᶠ N in X.line.systems D, ∀ᶠ i in iteratedPairUltrafilter,
      Under K ε N (old X '' X.tailChartSectionSet (fun n G => (Q + T) n (pairVal G 0)) i) := by
  filter_upwards [Model.systems_frac q r big p, Model.systems_finite D] with N h fin
  refine h.mono fun i ⟨u, y, γ, o, small, h⟩ => (((under_copy fin.countable γ fun _ => mem_image_of_mem _).left
    ⟨u, y, o, small, forall_mem_image.2 fun a m => mem_sup_ideal.1 (h a m)⟩).enlarge const).right (under_of_span ?_)
  rintro _ ⟨_, ⟨φ, m, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩
  obtain ⟨c, e⟩ := unit φ.2
  convert Submodule.smul_mem _ (MulOpposite.op c) (subset_span (mem_image_of_mem (old X) (show _ ∈ X.tailChartSectionSet (fun n G => (Q + T) n (pairVal G 0)) i from
    mul_mem_mul ⟨φ.1, ⟨m.1.1, fun G => (m.2 (pairVal G 0)).trans' (show _ ≤ G φ.1 + φ.2 * 0 by simp)⟩, rfl⟩ k))) using 0
  refine iff_of_eq (congrArg (· ∈ span Kᵐᵒᵖ _) ?_)
  rw [smul_eq, MulOpposite.unop_op, e, map_mul]
  exact (mul_assoc ..).trans ((rational X.k X.F ℚ).commute ..)

variable {X} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] (B : Fibred 𝓖 X ι)

namespace Fibred

instance : NeZero B.e := ⟨B.dim⟩

def LineBase : Type := (rational X.k B.Ω ℚ).G

instance : OpField B.LineBase := (rational X.k B.Ω ℚ).field
instance : Consts X.line.k B.LineBase := (rational X.k B.Ω ℚ).consts
instance : HasPoints X.line.k B.LineBase := (rational X.k B.Ω ℚ).points
instance : Consts B.LineBase X.line.F := ⟨((rational X.k B.Ω ℚ).lift (rational X.k X.F ℚ) (.same _ B.tower)).hom⟩

theorem line_tower (a) : emb B.LineBase X.line.F (emb X.line.k _ a) = emb X.line.k _ a := (Change.const ..).trans (by rw [Rational.lift_j]; rfl)
theorem line_new (q) : emb B.LineBase X.line.F ((rational X.k B.Ω ℚ).x q) = new X q := Rational.lift_x ..
theorem emb_lineBase_eq_line_inclusion (a) : emb B.LineBase X.line.F (emb B.Ω (rational X.k B.Ω ℚ).G a) = old X (emb B.Ω _ a) := Rational.lift_hom_emb ..

theorem line_const : range (emb X.line.k _) ⊆ range (emb B.LineBase X.line.F) := range_subset_iff.2 fun a => ⟨_, B.line_tower a⟩

theorem exists_large : ∃ (K : Type) (_ : OpField K) (c : K →ₒ X.line.F), range c = True.field (old X '' range (emb B.L X.F) ∪ range (new X)) :=
  exists_subfield _ (swaps_range X.line.k _) (range_subset_iff.2 fun a => subset_field _ (.inl ⟨_, B.le (B.const ⟨a, rfl⟩), const_compatibility X a⟩)) <| by
    rintro g _ (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
    exacts [.inl ⟨_, ⟨g • a, rfl⟩, by simp only [map_smul]⟩, .inr ⟨q, (Rational.fixed ..).symm⟩]

def Large : Type := B.exists_large.choose

instance : OpField B.Large := B.exists_large.choose_spec.choose
instance instConstsLargeFProdRealLine : Consts B.Large X.line.F := ⟨B.exists_large.choose_spec.choose_spec.choose⟩

theorem range_large : range (emb B.Large X.line.F) = True.field (old X '' range (emb B.L X.F) ∪ range (new X)) := B.exists_large.choose_spec.choose_spec.choose_spec

theorem mem_range_emb_large {a} (m : a ∈ range (emb B.L X.F)) : old X a ∈ range (emb B.Large _) := B.range_large.ge (subset_field _ (.inl ⟨a, m, rfl⟩))
theorem new_mem (q) : new X q ∈ range (emb B.Large _) := B.range_large.ge (subset_field _ (.inr ⟨q, rfl⟩))

theorem line_le : range (emb B.LineBase X.line.F) ⊆ range (emb B.Large _) := range_subset_iff.2 fun a => B.range_large.ge <|
  mem_field_line (rational X.k B.Ω ℚ) _ (fun q => subset_field _ (.inr ⟨q, (B.line_new q).symm⟩)) (fun a => subset_field _ (.inl ⟨_, B.le ⟨a, rfl⟩, (B.emb_lineBase_eq_line_inclusion a).symm⟩)) a

abbrev lineProduct : Product (Legs 𝓖) (Op (Sht (matrices L) n)) B.Large X.line.F ι :=
  have h : ∃ φ : X.line.F →ₒ UltraPower X.line.F late, (∀ s, φ (old X s) = .map late (old X) (B.T.Δ s)) ∧ ∀ q, φ (new X q) = .diag late (new X q) := exists_line_point _ _
  { f i := (old X).comp (B.T.f i)
    E := B.T.E
    z φ := old X (B.T.z φ)
    scalar g φ := by rw [← map_smul, B.T.scalar]
    legs i a := B.mem_range_emb_large (B.T.legs i a)
    swaps i := (swaps_range X.line.k _).mono (range_subset_iff.2 fun a => (B.below i ⟨a, rfl⟩).imp fun _ e => (congrArg (old X) e).trans (const_compatibility X a))
    top := top_unique fun a _ => mem_field_line (rational X.k X.F ℚ) (.id X.line.F) (fun q => subset_field _ (.inl (.inl (B.new_mem q)))) (fun a =>
      map_mem_field (old X) (by
        rintro _ ((m | ⟨φ, rfl⟩) | ⟨_, ⟨i, rfl⟩, s, rfl⟩) <;> apply subset_field
        exacts [.inl (.inl (B.mem_range_emb_large m)), .inl (.inr ⟨φ, rfl⟩), .inr (mem_iUnion.2 ⟨i, s, rfl⟩)]) (B.T.top.ge (Subring.mem_top a))) a
    apart i := by
      obtain ⟨K, _, -, c, -, -, -, e⟩ := B.T.exists_rest i
      refine IsApart.mono (IsApart.lim (G := X.line.F) (t := old X '' B.T.rest i ∪ range (new X)) (IsApart.mono (B.T.apart i) e.le) (rational X.k X.F ℚ).lim
        (fun _ => Rational.limEmb₂ ..) ?_) (field_le (isSub_field _) (union_subset (union_subset (B.range_large.le.trans (field_mono (union_subset_union_left _
          (image_mono fun _ m => .inl (.inl m))))) (range_subset_iff.2 fun φ => subset_field _ (.inl ⟨_, B.T.scalar_mem i φ, rfl⟩)))
            (iUnion₂_subset fun j h => range_subset_iff.2 fun s => subset_field _ (.inl ⟨_, B.T.factor_mem h s, rfl⟩))))
      rintro _ (⟨s, m, rfl⟩ | ⟨q, rfl⟩)
      · obtain ⟨s, rfl⟩ := e.ge (subset_field _ m)
        exact ⟨_, (UltraPower.map_diag ..).trans (Rational.limEmb₂ ..).symm⟩
      choose w k using fun q : ℚ => e.ge (subset_field _ (.inl (.inl (B.le (B.const ⟨algebraMap ℚ X.k q, rfl⟩)))))
      exact ⟨.mk late (w <| chi · q), .trans (by simp [k, Line.rat]) (Rational.lim_x ..).symm⟩
    rat := (old X).toRingHom.comp B.T.rat
    Δ := h.choose
    Δ_base a := field_le (isSub_eq h.choose.toRingHom (UltraPower.diag late).toRingHom)
      (by rintro _ (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨q, rfl⟩); exacts [(h.choose_spec.1 _).trans (by rw [B.T.Δ_base, UltraPower.map_diag]; rfl), h.choose_spec.2 q]) (B.range_large.le ⟨a, rfl⟩)
    Δ_factor i s := (h.choose_spec.1 (B.T.f i s)).trans (by rw [B.T.Δ_factor, UltraPower.map_diag]; rfl)
    Δ_scalar φ := (h.choose_spec.1 _).trans (by rw [B.T.Δ_scalar, UltraPower.map_mk]; rfl) }

theorem line_near {D} (c : IsConvex D) (p : 0 < ε) : ∀ᶠ N in X.line.systems D,
    Under X.line.k ε N (True.field (range (emb B.LineBase _) ∪ (range B.lineProduct.z ∪ ⋃ i, range (B.lineProduct.f i)))) := by
  obtain ⟨⟨Q, a⟩, T, b⟩ := And.intro (X.line.exists_near c) (X.line.exists_near X.line.isConvex_first)
  refine (eventually_near_section_fraction X B.line_const (⟨_, B.line_new ·⟩) a b X.line.vol_first (half_pos p)).mono fun N h => ?_
  obtain ⟨m, h⟩ := (Variety.eventually_pair_iff_eventually_eventually.1 h).exists
  have q : IsPolytope fun G : Val (X.E m) => (Q + T) m (pairVal G 0) := by convert ((a.add b).2 m).comp (.fst (X.E m) ℚ); ext <;> simp
  obtain ⟨i, h, k⟩ := (h.and ((((X.chart m).axioms.tendsto_pad _).mono_right (Model.sections_le_systems q)).eventually (B.near (X.isConvex q) (half_pos p)))).exists
  refine ((h.trans (Under.map (k := X.k) (K := B.LineBase) (old X).toRingHom (fun a => B.line_const ⟨a, (const_compatibility X a).symm⟩) k)).mono (add_halves ε).le).toField (fun a => subset_field _ (.inl ⟨a, rfl⟩))
    (forall_mem_image.2 fun _ => map_mem_field (old X) ?_)
  rintro _ (⟨a, rfl⟩ | ⟨φ, rfl⟩ | ⟨_, ⟨i, rfl⟩, s, rfl⟩) <;> apply subset_field
  exacts [.inl ⟨_, B.emb_lineBase_eq_line_inclusion a⟩, .inr (.inl ⟨φ, rfl⟩), .inr (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))]

def slow := (nonempty_slow (rational X.k B.Ω ℚ) B.chart (B.chart.alone.isVolume 0)).some

theorem line_ratio {N} (f : Set.Finite N) : Powers.IsRatio B.slow.pads N := by
  let R := rational X.k B.Ω ℚ
  refine image_id N ▸ Powers.Generates.ratio (F := R.G) (X := B.slow.chart.variety) (S := range R.x ∪ range (emb B.Ω R.G))
    (fun a => generated_of_field (fun _ => .mem) (mem_field_line R (.id _) (fun q => subset_field _ (.inl ⟨q, rfl⟩)) (fun s => subset_field _ (.inr ⟨s, rfl⟩)) a))
      (.id _) (fun _ => rfl) ?_ f
  rintro _ (⟨q, rfl⟩ | ⟨s, rfl⟩)
  · simpa [monomial] using! isRatio_scalar B.slow.chart.variety (0, q)
  exact isRatio_line _ B.slow (B.ratio (finite_singleton s))

set_option maxHeartbeats 800000 in
def line : Fibred 𝓖 X.line ι :=
  have values (i) := (B.values i).map (t := range (emb B.LineBase X.line.F)) (old X) (forall_mem_range.2 fun a => ⟨_, B.emb_lineBase_eq_line_inclusion a⟩)
  have rat (q) : B.lineProduct.rat q ∈ range (emb X.line.k _) := (B.rat q).imp fun a e => (const_compatibility X a).symm.trans (congrArg _ e)
  { Ω := B.LineBase
    L := B.Large
    tower := B.line_tower
    le := B.line_le
    V := B.V × ℚ
    e := B.e + 1
    dim := by simp
    chart := B.slow.chart
    stage := B.stage
    exp := B.exp.prodMap (.id ℚ)
    maps := ⟨fun φ => (map_mul ..).trans (congrArg₂ (· * ·) (B.line_new φ.2) ((B.emb_lineBase_eq_line_inclusion _).trans (congrArg _ (B.maps.x φ.1)))),
      ((X.slow _).tendsto_emb_image_sections.comp B.maps.base).congr fun _ => (image_comm B.emb_lineBase_eq_line_inclusion).symm⟩
    box := Fin.cons (0, 1) fun i => (B.box i, 0)
    vol_box := by
      have z := Lower.isPolytope_cube B.box
      refine (B.vol_box.trans_eq ((B.chart.alone.vol_eq (n := 0) z).trans ((one_mul _).symm.trans (B.chart.alone.vol_line_pt (B.chart.alone.isConvex z) zero_le_one).symm))).trans_eq
        (.trans (congrArg _ (funext fun p => ?_)) (B.slow.vol_eq (Lower.isPolytope_cube _)).symm)
      simp [Fin.sum_univ_succ, Lower.cube, Toric.seg, pt, add_comm]
    big := B.big.imp fun c => .imp_right fun h b => by
      have k : IsConvex (X.first + (b : ℝ) • B.Z) :=
        Limit.Divisors.add_mem X.isConvex_first (Limit.Divisors.smul_mem b.cast_nonneg (show IsConvex B.Z by
          convert X.isConvex ((Lower.isPolytope_cube B.box).comp B.exp); ext; simp [Fibration.Z, Lower.cube, Toric.seg]))
      refine le_of_le_of_eq (b := (b + 1 - -1) * X.vol (X.first + (b : ℝ) • B.Z)) ?_
        (.trans (by simp only [← add_smul]; simp) ((X.vol_line_max k k (a := -1) (b := b + 1) (by linarith [b.cast_nonneg (α := ℝ)])).symm.trans (congrArg _ (funext fun p => ?_))))
      · rw [pow_succ, ← mul_assoc, mul_comm]
        exact (mul_le_mul_of_nonneg_left (h b) b.cast_nonneg).trans (mul_le_mul_of_nonneg_right (by linarith) (X.vol_first.le.trans
          (Free.vol_mono (X := X) X.isConvex_first k (le_add_of_nonneg_right fun _ => by simp only [Pi.smul_apply, Pi.zero_apply, Fibration.Z]; positivity))))
      show _ = X.line.first p + b * ∑ i, max (X.lineVal B.stage p (B.exp.prodMap (.id ℚ) (Fin.cons (α := fun _ => B.V × ℚ) (0, 1) (fun i => (B.box i, 0)) i))) 0
      rw [max_add_add_left]
      simp only [first_line, Fin.sum_univ_succ]
      obtain z | z := le_total 0 p.2
      · rw [max_eq_right (by nlinarith [b.cast_nonneg (α := ℝ)])]; simp [z, abs_of_nonneg, Fibration.Z]; ring
      rw [max_eq_left (by nlinarith [b.cast_nonneg (α := ℝ)])]; simp [z, abs_of_nonpos, Fibration.Z]; ring
    ratio := B.line_ratio
    descends c q := ((B.line_near c (half_pos q)).and (Model.systems_finite _)).mono fun _ k _ m _ p =>
      (B.lineProduct.descends (isAmenable 𝓖 B.two) B.line_const B.line_le rat values k.1 k.2 p m).trans_eq (by ring)
    two := B.two
    T := B.lineProduct
    below i := range_subset_iff.2 fun a => (B.below i ⟨a, rfl⟩).imp fun _ e => (congrArg (old X) e).trans (const_compatibility X a)
    rat := rat
    values := values
    near := B.line_near
    𝓣 := B.𝓣
    rays i η q V v := (B.rays i η q _ (tendsto_image_line_systems X v)).imp fun _ => .imp_right fun h => h.mono fun _ ⟨A, μ, m, r⟩ => ⟨A, μ, mem_of_eq_of_mem (image_comp (old X) (B.T.f i) A) m, r⟩
    boxes ε q V v S s := by
      obtain ⟨δ, z, sub⟩ := (Model.hasBasis_systems 0).mem_iff.1 (B.boxes _ (half_pos q) _ (tendsto_image_line_systems X v) S s)
      have big := X.line.isBig_first.smul (half_pos z)
      obtain ⟨⟨Q, a⟩, T, b⟩ := And.intro (X.line.exists_near (Limit.Divisors.unit_mem (zero_mem _))) (X.line.exists_near big.1)
      have near : X.Near (0 + (δ / 2) • X.first) fun m G => (Q + T) m (pairVal G 0) := ⟨by simpa using (X.isBig_first.smul (half_pos z)).1,
        fun m => by convert ((a.add b).2 m).comp (.fst (X.E m) ℚ); ext <;> simp, fun η p => ((a.add b).3 η p).mono fun m h p => by simpa [first_line] using! h (p, 0)⟩
      refine (eventually_near_section_fraction X (B.line_const.trans B.line_le) B.new_mem a b big.3 (half_pos q)).mono fun N h => ?_
      obtain ⟨i, h, sys⟩ := (h.and (Model.tendsto_systems.1 near.tendsto_pad _ (half_pos z))).exists
      obtain ⟨R, m, ν, ⟨pos, U, v, card, box⟩, R', M, few, tiny, k⟩ := sub ((sys.absorb (half_pos z).le).mono (add_halves δ).le)
      classical
      refine ⟨_, m, ν, ⟨pos, U, (old X <| v ·), card, fun φ i => ⟨(box φ i).1.map _, ((exists_line_point _ B.T.Δ).choose_spec.1 _).trans
        (by rw [(box φ i).2.1, UltraPower.map_diag]), _, (box φ i).2.2, map_mul ..⟩⟩, R'.image (old X), M, Finset.card_image_le.trans few, tiny, ?_⟩
      replace k := k.map (old X).toRingHom fun a => B.mem_range_emb_large ⟨a, rfl⟩
      simp only [OpHom.coe_toRingHom, image_tens, image_tensAll, image_image] at k
      rw [Finset.coe_image]
      exact ((h.tens (under_of_span subset_span)).trans k).mono (by linarith) }

theorem exists_line_flow (φ : X.F →ₒ X.F) (t : ℚ) : ∃ ψ : X.line.F →ₒ X.line.F, 0 < t → (∀ s, ψ (old X s) = old X (φ s)) ∧ ∀ q, ψ (new X q) = new X (t • q) :=
  letI R := rational X.k X.F ℚ
  if p : 0 < t then (R.exists_hom ((emb X.F R.G).comp φ) (R.x.compAddMonoidHom (t • AddMonoidHom.id ℚ)) (fun g _ => R.fixed g _)
    (independent_comp R.independent φ (smul_right_injective ℚ p.ne'))).imp fun _ h _ => h else ⟨.id _, (absurd · p)⟩

variable {B} in
theorem Flows.exists_line (Φ : B.Flows) : ∃ Ψ : B.line.Flows, ∀ t > 0, (∀ s, Ψ.hom t (old X s) = old X (Φ.hom t s)) ∧ ∀ q, Ψ.hom t (new X q) = new X (t • q) := by
  choose ψ h using fun t => exists_line_flow (Φ.hom t) t
  have x {t} (p : 0 < t) (m) (φ : X.E m × ℚ) : ψ t ((X.line.chart m).x φ) = new X (t • φ.2) * old X (Φ.hom t ((X.chart m).x φ.1)) :=
    (map_mul ..).trans (congrArg₂ _ ((h t p).2 _) ((h t p).1 _))
  have mem {K : Type} [OpField K] [Consts K X.line.F] {a} (m : a ∈ True.field (range (emb K X.line.F))) : a ∈ range (emb K _) :=
    field_le (isSub_range (emb K X.line.F).toRingHom) le_rfl m
  refine ⟨⟨ψ, fun {t} p a => ?_, fun {t} p a => (Φ.const p a).imp fun b e => by rw [← const_compatibility, ← const_compatibility, (h t p).1, e], fun {t} p a => ?_, fun {t} p a => ?_,
    fun {t} p i s => ((h t p).1 _).trans (congrArg _ (Φ.factor p i s)), fun p m φ => (x p m φ).trans (by rw [Φ.x p]; rfl), fun {t} p k => ?_, fun m φ => ?_⟩, h⟩
  · refine field_le (isSub_eq ((ψ t⁻¹).comp (ψ t)).toRingHom (.id _)) le_rfl (mem_field_line (rational X.k X.F ℚ) (.id X.line.F) (fun q => subset_field _ ?_) (fun s => subset_field _ ?_) a)
    · exact (congrArg _ ((h t p).2 q)).trans (((h _ (inv_pos.2 p)).2 _).trans (congrArg _ (inv_smul_smul₀ p.ne' q)))
    exact (congrArg _ ((h t p).1 s)).trans (((h _ (inv_pos.2 p)).1 _).trans (congrArg _ (Φ.inv p s)))
  · refine mem (K := B.LineBase) (mem_field_line (rational X.k B.Ω ℚ) ((ψ t).comp (emb B.LineBase _)) (fun q => subset_field _ ?_) (fun s => subset_field _ ?_) a)
    · exact ⟨_, (B.line_new _).trans ((congrArg _ (B.line_new q)).trans ((h t p).2 q)).symm⟩
    obtain ⟨b, e⟩ := Φ.small p s
    exact ⟨_, (B.emb_lineBase_eq_line_inclusion b).trans (e ▸ (congrArg _ (B.emb_lineBase_eq_line_inclusion s)).trans ((h t p).1 _)).symm⟩
  · refine field_le ((isSub_range (emb B.Large X.line.F).toRingHom).comap (ψ t).toRingHom) ?_ (B.range_large.le ⟨a, rfl⟩)
    rintro _ (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
    exacts [(B.mem_range_emb_large (Φ.base p s)).imp fun _ e => e.trans ((h t p).1 _).symm, (B.new_mem _).imp fun _ e => e.trans ((h t p).2 q).symm]
  · obtain ⟨m, f, maps, val⟩ := Φ.maps p k
    refine ⟨m, f.prodMap (t • .id ℚ), ⟨fun φ => (x p k φ).trans (by rw [maps.x]; rfl), ((X.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm (h t p).1).symm⟩, fun y φ => ?_⟩
    show X.val m y.1 (f φ.1) + (t * φ.2 : ℚ) * y.2 = t * (X.val k y.1 φ.1 + φ.2 * y.2)
    rw [val]; push_cast; ring
  obtain ⟨j, quot⟩ := Φ.quot m φ.1
  refine ⟨j + 1, fun V v => ?_⟩
  obtain ⟨q, u, k, word⟩ := quot _ (tendsto_image_line_systems X v)
  refine ⟨old X q, u.map _, by simpa using k, pow_succ' B.line.letters j ▸ ⟨new X φ.2, ⟨.inl (B.new_mem _), AddChar.val_isUnit ..⟩, _,
    pow_subset_pow_left (s := old X '' B.letters) ?_ ((image_pow (old X) ..).le ⟨_, word, rfl⟩), by rw [map_mul]; exact (mul_assoc ..).symm⟩⟩
  rintro _ ⟨_, ⟨m | ⟨_, ⟨i, rfl⟩, s, rfl⟩, u⟩, rfl⟩
  exacts [⟨.inl (B.mem_range_emb_large m), u.map _⟩, ⟨.inr (mem_iUnion.2 ⟨i, s, rfl⟩), u.map _⟩]

end Fibred
end FormsAsCovers.Summit.Diagonal.True
