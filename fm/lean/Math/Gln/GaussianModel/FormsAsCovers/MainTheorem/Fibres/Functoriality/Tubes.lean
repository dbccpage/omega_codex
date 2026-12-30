import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.CycleSeries

namespace FormsAsCovers.Summit.Fibres
open Grand Grand.Limit Filter Topology NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Near FormsAsCovers.Near.Copy FormsAsCovers.Infinity.True
open FormsAsCovers.Graph (Pair IsGauss graph)
open FormsAsCovers.Tests.Flat (Label std frame seen)
open FormsAsCovers.Tests.Global (Charts space look columns mark size span Lattices)
open FormsAsCovers.Tube (view)
open FormsAsCovers.Infinity.True.Finite (on)
open MvPolynomial (X rename)
open scoped Matrix.Norms.Operator

variable {n N : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n}

variable (n N) in
theorem eventually_splits : ∀ᶠ ε in 𝓝[>] 0, ∀ {δ} (f : Parts n δ) {F}, (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ ε) → AddsUp N f F → Splits f.c (partFn N f) F 0 := by
  filter_upwards [eventually_close n N (by norm_num : (0 : ℝ) < 5⁻¹)] with ε close δ f F supp sum
  replace close {i a} (ne : f.w i (columns a) ≠ 0) := close a (supp i _ ne)
  have narrow i : Narrow (f.w i) := fun a ne => (close ne).1
  have value {x g} i (a : x ∈ Global.frames n) (b : (g, 1) ∈ Global.frames n) : partFn N f i (span N (x * (g, 1))) = push (mark N (f.h i).1) (f.w i) (about (mark N x) g) := by
    rw [about_mark]; exact Set.indicator_of_mem (Set.mem_image_of_mem _ (mul_mem a b)) _
  have basis {i x} (ne : partFn N f i x ≠ 0) : ∃ g, (g, 1) ∈ Global.frames n ∧ span N ((f.h i).1.1 * (g, 1)) = x ∧ f.w i (columns g.1) ≠ 0 := by
    obtain ⟨⟨y, m, rfl⟩, ne⟩ := Set.indicator_apply_ne_zero.1 ne
    obtain ⟨g, e, ne⟩ := push_ne ne
    exact ⟨g, (close ne).2.2 g rfl _ (f.h i).1.2 y m e, by rwa [← about_mark], ne⟩
  refine ⟨fun i x m => ?_, fun i x ne => ?_, sum, fun e => ⟨fun i => 2 ^ e * (i + 2) ^ e, by simpa only [mul_left_comm] using (f.rapid e).mul_left (2 ^ e),
    fun i => ⟨by positivity, fun x k => ?_⟩⟩⟩
  · obtain ⟨_, k⟩ := (narrow i).exists_chart (N := N) (f.gentle i)
    obtain ⟨v, s, e⟩ := k (max 2 (max (size (f.h i).1.1.1) (size x.1))) (le_max_left ..) (mark N (f.h i).1) (mark N x)
      (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
    obtain ⟨C, lip⟩ := ((s.smooth.of_le one_le_two).comp (columnsL (n := n)).contDiff).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 1 20⁻¹)
    refine ⟨C, fun g g' a b p q => ?_⟩
    rw [value i m a, value i m b, e _ (by linarith), e _ (by linarith), ← dist_eq_norm]
    exact lip.le_add_mul (mem_closedBall_iff_norm.2 p) (mem_closedBall_iff_norm.2 q)
  · obtain ⟨g, -, rfl, k⟩ := basis ne
    refine le_of_eq_of_le ?_ ((close k).2.1.trans (by norm_num))
    rw [Global.spot_span, Prod.fst_mul, Units.val_mul, Matrix.det_mul, abs_mul, (f.h i).2]; simp
  obtain ⟨g, m, rfl, ne⟩ := basis k
  refine ⟨_, mul_mem (f.h i).1.2 m, rfl, ?_⟩
  have := Global.size_pos ((f.h i).1.1 * (g, 1)).1
  have le : size ((f.h i).1.1 * (g, 1)).1 ≤ (i + 2) * 2 := Global.size_mul.trans (mul_le_mul ((f.size i).trans (by simp))
    (Global.size_le ((narrow i _ ne).trans (by norm_num))) (Global.size_pos _).le (by positivity))
  grw [value i (f.h i).1.2 m, (narrow i).push_eq (narrow i _ ne), (f.gentle i).abs_le, le, mul_one, mul_pow, mul_comm]

theorem eventually_cycles [IsGauss (Fld n)] (fam : IsFamily pr) (rank : 2 ≤ frank n) : ∀ᶠ ε in 𝓝[>] 0, ∀ {i C t l}, IsBases (n := n) i C t l →
    ∀ {j d W D δ M} (A : Tubes j N d pr W D ε δ t l), IsQuarter pr N d M W → ∀ {Θ ξ η c},
    (∀ q : Many n P j, max |A.data.ξ q - ξ q| |A.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)) →
    IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ →
    ∀ (f : Parts n δ) {F}, (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ min δ ε) → AddsUp N f F →
      AreCycles pr W f.c (fun i p => A.e (f.h i, p)) (fun i p => f.w i (A.data.g (f.h i, p))) (fun i => Θ.rename fun u p => u (f.h i, p)) F 0 := by
  obtain ⟨K⟩ := fam.nonempty_charts (N := N) rank
  have lim := (Units.continuous_val.tendsto _).comp (Flat.tendsto_frame (n := n))
  have unit : ∀ᶠ y in 𝓝 (std (n := n)), columns (frame y).1 = y :=
    ((Continuous.matrix_transpose (A := fun y : Label n => Matrix.of y) continuous_id).continuousAt.eventually
      (Units.isOpen.mem_nhds ⟨1, by rw [← Global.columns_one]; rfl⟩)).mono fun y ⟨g, e⟩ => by
        rw [show y = columns g.1 from congrArg columns e.symm, Global.frame_columns]
  filter_upwards [Flat.eventually_near (unit.and (((lim.sub_const 1).norm.eventually_le_const (u := K.δ) (by simpa using K.pos)).and
    ((((continuous_id.matrix_det.tendsto _).comp lim).log (by simp)).abs.eventually_le_const (u := 1 / 5) (by simp)))), self_mem_nhdsWithin, eventually_parts K, eventually_splits n N]
    with ε near (pε : 0 < ε) parts splits _ _ t l bases j d W D δ M A under Θ ξ η c close thom f F supp sum
  have small i y ne := (supp i y ne).trans (min_le_right ..)
  refine ⟨_, splits f small sum, ?_⟩
  rintro _ rfl i
  obtain ⟨-, -, inside, value⟩ := (parts f small).1 i
  beta_reduce
  generalize f.h i = h at inside value ⊢
  let φ (p : sharp pr) : Many n P j := (h, p.1)
  have chart := K.isChart h.1
  have see p y : seen (view ((φ p).pair pr).chain 1) y = look (view (pr p).chain 1) (Global.move h.1 y) := by rw [Global.seen_eq, Many.view_eq, Global.look_look]; rfl
  have zp p M : (view ((φ p).pair pr).chain 1).zp M = (pr p).chain.zp M := by simp [Many.pair, Pair.move, φ]
  have z p : (view ((φ p).pair pr).chain 1).z = 0 := (Tube.view_z.trans (Chain.smul_z ..)).trans p.2
  have copy : IsCopy (space (sharp pr)) (whole _) ⟨φ, fun _ _ e => Subtype.ext (congrArg Prod.snd e)⟩ := fun u c => ⟨_, c.2 h, rfl⟩
  have core p (q : 0 < A.e (φ p)) : (K.patch h.1).label p = A.data.g (φ p) ∧ A.e (φ p) ≤ (K.patch h.1).e p := by
    have := A.data.labelled _ q
    generalize A.data.g (φ p) = y at this
    obtain ⟨-, d, s, acc, le⟩ | k := this
    swap; · exact absurd (z p) k.1.z_pos.ne'
    replace near := near (d.trans (half_le_self pε.le))
    rw [see] at s acc le; rw [zp, ← Tube.view_zParameter (h := 1)] at le
    obtain ⟨a, b⟩ := chart.core near.2.1 s acc (sub_pos.1 (q.trans_le le))
    exact ⟨by rw [← near.1, ← a, chart.frame (q.trans_le (le.trans b.ge))]; rfl, le.trans b.ge⟩
  have flat {u v : Many n P j → ℝ} {a : sharp pr → ℝ} {T} (f : (whole _).FlatOn T fun q => u q - v q) (pa : ∀ p, 0 ≤ a p)
      (e : ∀ p, 0 < A.e (φ p) → a p = min ((K.patch h.1).e p) (v (φ p)) ∧ (v (φ p) ≤ (K.patch h.1).e p → φ p ∈ T)) : (space _).FlatOn {p | a p < A.e (φ p)} (u ∘ φ - a) := by
    have on p (q : a p < A.e (φ p)) : φ p ∈ T ∧ a p = v (φ p) := by have x := pa p; have y := e p; have z := (core p (x.trans_lt q)).2; clear * - q x y z; grind
    obtain ⟨⟨_, c, x⟩, _, c', y⟩ := f
    exact ⟨⟨_, copy _ c, fun p m => (congrArg (u (φ p) - ·) (on p m).2).trans (x (on p m).1)⟩, _, copy _ c', fun p m => (congrArg (fun x => -(u (φ p) - x)) (on p m).2).trans (y (on p m).1)⟩
  have ages (p : sharp pr) (q : 0 < (K.patch h.1).e p) := bases.ages (pr p).fixed (h := Global.Frame.toGL (Global.move h.1 ((K.patch h.1).label p)))
    ((Global.frames n).mul_mem h.1.2 (chart.linear q)) (by rw [Global.view_toGL]; exact chart.stays q)
  simp only [Global.view_toGL] at ages
  have same : A.data.ξ ∘ φ = ξ ∘ φ ∧ A.data.η ∘ φ = η ∘ φ := by
    simp only [funext_iff, ← forall_and]; intro p; simpa [show (pr (φ p).2).chain.z = 0 from p.2, sub_eq_zero] using close (φ p)
  refine ⟨.of K h.1, copy.div A.data.tube.div.2, fun p => ⟨(le_min_iff.1 (A.data.tube.edge.nonneg (φ p))).1,
    (le_or_gt _ 0).elim (·.trans ((K.patch h.1).isLabel.nonneg p)) (core p · |>.2)⟩, fun _ => (f.gentle i).abs_le _,
    fun p q => (congrArg _ (value p q)).trans_le ((f.gentle i).abs_le _), inside,
    fun p q => ((value p (q.trans_le (core p q).2)).trans (congrArg _ (core p q).1)).symm, fun p (q : 0 < (K.patch h.1).e p) ne => ?_,
    A.data.ξ ∘ φ, copy.div A.data.tube.edge.left.div, A.data.η ∘ φ, copy.div A.data.tube.edge.right.div, ?_, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨pos, main, -⟩ := K.band_eq_graph_mul₂ (ψ := 0) fam.dets (fun p _ => fam.tropical p) q (by simp)
    obtain ⟨l₁, l₂⟩ := le_min_iff.1 ((supp i _ (ne_of_eq_of_ne (value p q).symm ne)).trans' (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 NeZero.one_le)))
    have band := (under p).finite (le_of_eq_of_le (by rw [Charts.point, Global.spot_span, Global.move, Prod.fst_mul, Units.val_mul, Matrix.det_mul, abs_mul, h.2]; simp) (near l₂).2.2) pos.ne'
    obtain ⟨_, F, finds, e⟩ := A.finds
    have deep := finds.le_sharp (z p) l₁ (see p _ ▸ chart.stays q) (see p _ ▸ chart.accurate q)
    rw [see, zp, zp] at deep
    rw [p.2.out, Charts.point, Global.spot_span] at band
    have : 4 * W p ≤ max (F (φ p)) 0 + (K.patch h.1).main p := by linarith [chart.main q]
    show max (W p - A.e (φ p)) 0 ≤ (K.patch h.1).main p
    rw [e, Infinity.Pole.cutOff, show (φ p).2 = p.1 from rfl]
    clear * - this main; grind
  · rw [same.1, same.2, MvPolynomial.rename_rename, ← Ideal.mem_span_singleton]
    exact thom_mem thom (φ := φ) (fun p => mul_eq_zero_of_right _ p.2) (Ideal.mem_span_singleton_self _)
  · exact flat (A.data.finite.left i) ((K.patch h.1).left.nonneg i) fun p q =>
      have r := q.trans_le (core p q).2; ⟨by rw [see, ← (core p q).1, (ages p r i).1]; exact chart.a r i, fun _ => ⟨q, z p⟩⟩
  · exact flat (A.data.finite.right i) ((K.patch h.1).right.nonneg i) fun p q =>
      have r := q.trans_le (core p q).2; ⟨by rw [see, ← (core p q).1, (ages p r i).2]; exact chart.b r i, fun le => ⟨⟨q, z p⟩, le.trans (by
        rw [see, ← (core p q).1]; linarith [chart.le r, (view (pr p).chain 1).fibreWeight_nonneg N])⟩⟩

end FormsAsCovers.Summit.Fibres
