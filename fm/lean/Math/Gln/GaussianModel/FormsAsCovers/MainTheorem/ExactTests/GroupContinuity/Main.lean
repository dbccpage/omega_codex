import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.FrameAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Defs

namespace FormsAsCovers.Summit.Exact
open Grand Real Filter Topology NumberField FormsAsCovers.Infinity
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (Labelled TrueTube Many IsQuarter slot toComplex)
open FormsAsCovers.Infinity.True.Tubes (Planar Generic IsTrue wt frameComplexMatrix back exp_phase)
open Polar (move)
open FormsAsCovers.Tests.Flat (IsUnits Label std seen eventually_small)
open FormsAsCovers.Tests.Global (Frame frames adelic look mark)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds)
open Pole (cutOff)

variable {n N d : ℕ} {P : Type} [Divisors P] {y : Frame n} {ε δ θ r : ℝ}

namespace Timed

structure Alone (c : Chain n) (ε r : ℝ) : Prop where
  unique {g A B E g' A' B' E'} : Sits c r g A B E → Sits c r g' A' B' E' → g = g'
  pos : 0 < ε
  le : √n * ε ≤ r
  small : n * r ≤ 8⁻¹

theorem labelled_dist {c : Chain n} {e g} : Labelled c N ε e g → dist g std ≤ ε
  | .sharp _ d .. => d
  | .blurred h .. => Deep.dist_labelOf h

variable [NeZero n]

namespace Alone
variable {c c' : Chain n} {e e' : ℝ} {g g' : Label n} (h : Alone c' ε r)
include h

theorem inner : ε ≤ r := h.le.trans' (le_mul_of_one_le_left h.pos.le (one_le_sqrt.2 (Nat.one_le_cast.2 NeZero.one_le)))

theorem fine (lab : Labelled c N (ε / 2) e g) : n * dist g std ≤ 8⁻¹ := by grw [labelled_dist lab, half_le_self h.pos.le, h.inner, h.small]

theorem le_one (lab : Labelled c N (ε / 2) e g) : dist g std ≤ 1 := by nlinarith [h.fine lab, Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := n))]

theorem eq {A B E} (lab : Labelled c' N (ε / 2) e' g') (s : Sits c' r g A B E) : g' = g := by
  obtain ⟨z, d, st, -, -⟩ | ⟨b, -, -⟩ := lab.mono ((half_le_self h.pos.le).trans h.inner)
  exacts [h.unique (.sharp z d st) s, h.unique (.blurred b) s]

variable (S : Slight θ y.1.1) (le : θ ≤ ε / 2)
include S le

theorem near (lab : Labelled c N (ε / 2) e g) : dist (turn y.1 g) std ≤ ε := by linarith [S.dist_le (h.le_one lab), labelled_dist lab]

theorem inPatch {b} (lab : Labelled c N (ε / 2) e (Deep.labelOf b)) (k : Patch.InPatch c (ε / 2) b) : Patch.InPatch (adelic y • c) r (ball y c b) :=
  inPatch_of (isBlurred_ball k.1) (h.le.trans' (mul_le_mul_of_nonneg_left (h.near S le lab) (sqrt_nonneg _))) (S.rho_le.trans (by linarith [k.small, h.inner]))

theorem eq_turn [NeZero N] (one : (mark N y).2 = 1) (eq : c' = adelic y • c) (lab : Labelled c N (ε / 2) e g) (lab' : Labelled c' N (ε / 2) e' g') : g' = turn y.1 g := by
  subst eq
  obtain ⟨z, -, s, a, -⟩ | ⟨k, -, -⟩ := id lab
  exacts [h.eq lab' (.sharp ((Chain.smul_z ..).trans z) ((h.near S le lab).trans h.inner) (stays_turn one (h.fine lab) s a).1), h.eq lab' (.blurred (h.inPatch S le lab k))]

end Alone

variable [NeZero N] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n} {t l : Fin (frank n) → Fin n → ℤ} {W D e : P → ℝ}

omit [NeZero n] in
theorem eventually_frame (h : frames n) {Φ : Matrix (Fin n) (Fin n) ℝ → Prop} (near : ∀ᶠ a in 𝓝 1, Φ a) : ∀ᶠ g in 𝓝 1, g ∈ linearGL n → ∃ y ∈ frames n, Φ y.1.1 ∧ (mark N y).2 = 1 ∧
    ∀ c : Chain n, look (view (g • c) 1) h = adelic y • look (view c 1) h := by
  let m : GL (Fin n) 𝔸 := 𝔸.ratGL (Tube.coords n).mat
  refine ((Continuous.tendsto' (f := fun g => (m * adelic h.1)⁻¹ * g * (m * adelic h.1)) (by fun_prop) 1 1 (by group)).eventually (Steady.eventually_adelic (N := N) near)).mono
    fun g ⟨y, eq, S, one⟩ lin => ⟨y, ?_, S, one, fun c => by simp [look, view, m, eq, mul_smul]⟩
  have : Frame.toGL y = (Frame.toGL h.1)⁻¹ * g * Frame.toGL h.1 := show m * adelic y * m⁻¹ = (m * adelic h.1 * m⁻¹)⁻¹ * g * (m * adelic h.1 * m⁻¹) by rw [eq]; group
  exact Subgroup.mem_comap.2 (this ▸ mul_mem (mul_mem (inv_mem (Subgroup.mem_comap.1 h.2)) lin) h.2)

theorem sub_finite (T : TrueTube pr t l N ε δ W D e) (times : HasTimes T) {p q} (h : Alone (view (pr q).chain 1) ε r) (S : Slight θ y.1.1) (le : θ ≤ ε / 2)
    (one : (mark N y).2 = 1) (eq : view (pr q).chain 1 = adelic y • view (pr p).chain 1) (ep : 0 < e p) (eq' : 0 < e q) (z : (view (pr p).chain 1).z = 0) :
    T.ξ p - T.ξ q = lag y (view (pr p).chain 1) ∧ T.η q - T.η p = lag y (view (pr p).chain 1) := by
  have lab := T.labelled p ep; have tp := times p ep z; have tq := times q eq' (by rwa [eq, Chain.smul_z])
  rw [h.eq_turn S le one eq lab (T.labelled q eq'), eq] at tq
  generalize T.g p = g at lab tp tq
  obtain ⟨-, -, s, a, -⟩ | ⟨k, -, -⟩ := id lab
  · have := tp.1.turn tq.1 (h.fine lab) s
    exact ⟨this, by linarith [tp.2, tq.2, (stays_turn one (h.fine lab) s a).2.2]⟩
  exact absurd z k.1.z_pos.ne'

omit [NeZero n] [NeZero N] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem labelled_ball {c : Chain n} {e g} (z : c.z ≠ 0) : Labelled c N ε e g → ∃ b, Patch.InPatch c ε b ∧ Patch.HasCells b N (fun i => 𝔸.finite (Tube.diag (Pi.single i 1))) ∧ g = Deep.labelOf b
  | .sharp e .. => (z e).elim
  | .blurred h c _ => ⟨_, h, c, rfl⟩

variable {K : Patch.Complexify n (frank n)} {η : ℝ}

variable (K) in
def Keeps (h : Near.Copy.Unimodular n) (η : ℝ) (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  letI m := frameComplexMatrix K h * .of (toComplex K a) * back K h
  IsUnit m.det ∧ ∀ s x, Generic x → |slot s x - slot s (move m 1 x)| ≤ η

theorem eventually_keeps (R : Planar K pr) (h) (pos : 0 < η) : ∀ᶠ a in 𝓝 1, Keeps K h η a := by
  have lim : Tendsto (fun a => Matrix.of (toComplex K a)) (𝓝 1) (𝓝 1) := Continuous.tendsto' (f := fun a => Matrix.of (toComplex K a))
    (toComplex K).continuous_of_finiteDimensional _ _ (by ext; simp [toComplex, Matrix.one_apply, Pi.single_apply])
  replace lim := (lim.const_mul (frameComplexMatrix K h)).mul_const (back K h)
  rw [mul_one, mul_eq_one_comm.1 R.back_mul_fore_eq_one] at lim
  filter_upwards [lim.eventually Steady.eventually_slight, lim.eventually (Steady.eventually_slots pos)] with a slight slots
  exact ⟨slight.unit, fun s x gen => let ⟨ψ, g, e⟩ := slots s; by simpa [e x gen] using (g _ Steady.norm_rays).1⟩

theorem slot_sub (R : Planar K pr) {j u} {T : Near.Copy.Tubes j N d pr W D ε δ t l} (real : IsTrue K T u) (timed : HasExactFiniteSlotValues K T u)
    (leaf : ∀ {c b}, Patch.IsComplex K c → Patch.InPatch c ε b → ∃ x, Patch.Represents K b.toBallForms x ∧ Generic x) {p q : Many n P j} (same : q.1 = p.1)
    (h : Alone (view (q.pair pr).chain 1) ε r) (S : Slight θ y.1.1) (le : θ ≤ ε / 2) (one : (mark N y).2 = 1) (lin : y ∈ frames n) (keeps : Keeps K p.1 η y.1.1)
    (eq : view (q.pair pr).chain 1 = adelic y • view (p.pair pr).chain 1) (ep : 0 < T.e p) (eq' : 0 < T.e q) (s) :
    |(u s).1 p - (u s).1 q - -wt s * lag y (view (p.pair pr).chain 1)| ≤ η * (pr p.2).chain.z := by
  have zed (q : Many n P j) : (view (q.pair pr).chain 1).z = (pr q.2).chain.z := Tube.view_z.trans (Chain.smul_z ..)
  have ez : (pr q.2).chain.z = (pr p.2).chain.z := by rw [← zed, eq, Chain.smul_z, zed]
  obtain z | z := (pr p.2).chain.z_nonneg.eq_or_lt'
  · obtain ⟨x, x'⟩ := sub_finite T.data timed.times h S le one eq ep eq' ((zed p).trans z)
    obtain ⟨c, close⟩ := real.close
    have a := close p; have b := close q
    simp only [ez, z, mul_zero, max_le_iff, abs_nonpos_iff] at a b ⊢
    obtain (_ | _) | s := s
    · simp only [wt, Sum.elim_inl, cond]; linarith
    · simp only [wt, Sum.elim_inl, cond]; linarith
    obtain ⟨c, small⟩ := timed.small s
    have a := small p; have b := small q
    simp only [ez, z, mul_zero, abs_nonpos_iff] at a b
    simp [wt, a, b]
  have half := half_le_self h.pos.le
  obtain ⟨b, k, cells, eg⟩ := labelled_ball (by rw [zed]; exact z.ne') (T.data.labelled p ep)
  obtain ⟨b', k', cells', -⟩ := labelled_ball (by rw [zed, ez]; exact z.ne') (T.data.labelled q eq')
  obtain rfl := (eq ▸ h.inPatch S le (eg ▸ T.data.labelled p ep) k).unique (k'.mono (half.trans h.inner)) (by linarith [h.small])
  obtain ⟨x, rep, gen⟩ := leaf (by rw [Many.view_eq]; exact R.isComplex_look) (k.mono half)
  replace gen := gen.move (γ := 1) (Matrix.isUnit_det_of_left_inverse (R.back_mul_fore_eq_one (h := p.1))) (by simp)
  have gen' := gen.move (γ := 1) keeps.1 (by simp)
  have first : (u s).1 p = _ * slot s (move (frameComplexMatrix K p.1) 1 x) := real.values s p.1 p.2 b x ⟨k.mono half, cells, rep⟩
  have second : (u s).1 q = _ * slot s (move (frameComplexMatrix K q.1) 1 _) :=
    real.values s q.1 q.2 _ _ ⟨k'.mono half, cells', represents_act (rep.flow (lag y (view (p.pair pr).chain 1) / (view (p.pair pr).chain 1).z)) (R.toReal_eq lin)⟩
  have conj a : move (frameComplexMatrix K p.1) 1 (move a 1 x) = move (frameComplexMatrix K p.1 * a * back K p.1) 1 (move (frameComplexMatrix K p.1) 1 x) := by simp only [Polar.move_move, mul_assoc, R.back_mul_fore_eq_one, mul_one]
  rw [same, ez, Polar.move_rescale, Polar.move_rescale, conj, ← (gen'.rescale (exp_phase _)).level, True.Tubes.weight_level s _ _ (exp_phase _) _ gen'.1, gen'.level,
    Complex.norm_of_nonneg (exp_pos _).le, log_exp, zed] at second
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (keeps.2 s _ gen) z.le)
  rw [← abs_of_pos z, ← abs_mul, first, second]; congr 1; field_simp; ring

theorem exists_le [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (T : TrueTube pr t l N ε δ W D e) (alone : ∀ p, Alone (view (pr p).chain 1) ε r)
    (finds : ∃ C F, Finds N (fun p => view (pr p).chain 1) (ε / 2) δ C d F ∧ e = cutOff F W) {M} (pM : 0 ≤ M) (under : IsQuarter pr N d M W) (pδ : 0 < δ)
    (margin : √n * (θ + (θ + δ / n)) ≤ δ) : ∃ C, ∀ {y : Frame n} p q, Slight θ y.1.1 → (mark N y).2 = 1 → view (pr q).chain 1 = adelic y • view (pr p).chain 1 → W q = W p →
      0 < e p → dist (T.g p) std ≤ θ + δ / n → e p ≤ e q + C * (pr p).chain.z + (pr p).chain.zp d := by
  obtain ⟨C, F, finds, rfl⟩ := finds
  refine ⟨log 2 + |C| + |log δ|, fun {y} p q S one eq eW pos near => ?_⟩
  have h := alone p; have old := T.labelled p pos
  have wide := (half_le_self h.pos.le).trans h.inner
  have := (pr p).chain.z_nonneg; have := (pr p).chain.fibreWeight_nonneg N; have pd := (pr p).chain.fibreWeight_nonneg d
  obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using pos
  have lab : Labelled (view (pr p).chain 1) N (ε / 2) (F p) (T.g p) := by
    obtain z | z := (view (pr p).chain 1).z_nonneg.eq_or_lt'
    · obtain ⟨g, d, s, a, le⟩ := finds.sharp z (pW.trans lt)
      exact h.eq old (.sharp z (d.trans wide) s) ▸ .sharp z d s a le
    obtain ⟨b, k, cells, le⟩ := finds.blurred z (by
      simp only [Tube.view_z, Patch.view_one_mirror_z] at z ⊢
      obtain z' | z' := le_or_gt (pr p).chain.mirror.z 0
      · linarith
      simpa only [Pole.legs_det] using ((under p).pole (Pole.isQuaternion_det hi two z z').1 (by positivity)).2) (pW.trans lt)
    exact h.eq old (.blurred (k.mono wide)) ▸ .blurred k cells le
  have key := S.le_finds one finds pδ eq lab (h.fine lab) (by grw [S.dist_le (h.le_one lab), near, margin])
  rw [Tube.view_z, Tube.view_zParameter] at key
  have pC : 0 ≤ (log 2 + |C| + |log δ|) * (pr p).chain.z := by positivity
  generalize (log 2 + |C| + |log δ|) * (pr p).chain.z = x at key pC
  clear * - key pC pd eW pW; grind [cutOff]

omit [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [HasField n] in
theorem vars_thomPoly {X : Type} (u : Thom.Slot n → X) : ↑(Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (R := ℝ) (u s))).vars ⊆ Set.range u :=
  have mem s := (MvPolynomial.X_mem_supported (R := ℝ)).2 (Set.mem_range_self (f := u) s)
  MvPolynomial.mem_supported.1 <| Thom.Graded.thomPoly (G := fun _ a (_ : ℤ) => a ∈ MvPolynomial.supported ℝ (Set.range u)) (v := 0)
    ⟨fun _ => zero_mem _, one_mem _, sub_mem, mul_mem⟩ fun a => by unfold Thom.slots; split; exacts [add_mem (mem _) (mem _), mem _]

omit [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [HasField n] in
theorem eventually_generic {k} [NeZero k] (K : Patch.Complexify n k) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {c b}, Patch.IsComplex K c → Patch.InPatch c ε b → ∃ x, Patch.Represents K b.toBallForms x ∧ Generic x := by
  obtain ⟨⟨r, pos, leaf⟩, A, -, comp⟩ := And.intro (Patch.exists_leaf K) (Patch.exists_comparable K)
  filter_upwards [Ioc_mem_nhdsGT pos, nhdsWithin_le_nhds (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually (Patch.eventually_leafPatch (k := k) one_pos))]
    with ε le patch c b cx on
  obtain ⟨x, rep⟩ := leaf cx (on.mono le.2)
  have tame := rep.tame on.1
  exact ⟨x, rep, tame.p_ne, fun e => tame.alpha_ne _ (Unit.probe_ne_zero (0, 0, true)) (by simp [alphaAt, e]), norm_pos_iff.1 ((patch _ ((comp rep).2.1 ε on) tame).2.trans_lt' (by norm_num))⟩

end Timed

open Timed in
theorem eventually_drift [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {pr : P → Pair n} (h : True.IsFamily pr) {i : 𝓞 (Fld n)} (hi : i * i = -1)
    (two : fdeg n = 2) {K t l} (bases : Near.Copy.IsBases i K t l) : ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ A : TubeFamily N pr ε, A.K = K → A.Drift := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  have U : IsUnits fun p => (pr p).chain := ⟨h.chains.2, h.chains.3⟩
  have big : (1 : ℝ) < n := Nat.one_lt_cast.2 (by have := Fintype.card_congr (restrictionIndexEquiv n); simp [two] at this; linarith [fieldRank_pos n])
  obtain ⟨⟨j, V⟩, _, py, good⟩ := And.intro (Many.isUnits U).exists h.good
  have R : Planar K pr := ⟨⟨i, hi, bases.rot⟩, U, fun p => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good p)).planar⟩
  obtain ⟨r, pos, unique, small⟩ := (eventually_mem_nhdsWithin.and ((Pole.eventually_unique V).and (eventually_small n (r := 8⁻¹)))).exists
  filter_upwards [eventually_ne_atTop 0] with N ne
  have : NeZero N := ⟨ne⟩
  filter_upwards [eventually_small √n pos, eventually_generic K, self_mem_nhdsWithin] with ε le leaf (pε : 0 < ε) A eK f k η pη
  subst eK
  have alone (q : Many n P A.j) : Alone (view (q.pair pr).chain 1) ε r := ⟨fun a b => (unique (p := q) a b).1, pε, le, small⟩
  have ez (q : Many n P A.j) : (q.pair pr).chain.z = (pr q.2).chain.z := Chain.smul_z ..
  obtain ⟨θ₀, p₀, uniform⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_closedBall std (ε / 2)).uniformContinuousOn_of_continuous (f.gentle k).smooth.continuous.continuousOn) η pη
  have margin : ∀ᶠ θ in 𝓝 0, √n * (θ + (θ + A.δ / n)) ≤ A.δ := (Continuous.tendsto (f := fun θ => √n * (θ + (θ + A.δ / n))) (by fun_prop) 0).eventually_le_const <| by
    rw [zero_add, zero_add, ← mul_div_assoc, div_lt_iff₀' (by linarith)]
    exact mul_lt_mul_of_pos_right ((sqrt_lt' (by linarith)).2 (by nlinarith)) A.pos
  obtain ⟨θ, pθ, margin, l₀, half⟩ := (margin.and ((eventually_le_nhds p₀).and (eventually_le_nhds (half_pos pε)))).exists_gt
  have frame := Timed.eventually_frame (N := N) (f.h k).1 ((Timed.eventually_slight pθ).and (eventually_keeps R (f.h k) pη))
  obtain ⟨C, tube⟩ := Timed.exists_le hi two A.tubes.data alone A.tubes.finds A.nonneg (Many.isQuarter A.quarter) A.pos margin
  filter_upwards [frame, (continuous_inv.tendsto' 1 1 inv_one).eventually frame] with g there home lin
  obtain ⟨⟨y, mem, ⟨S, keeps⟩, one, there⟩, y', -, ⟨S', -⟩, one', home⟩ := And.intro (there lin) (home (inv_mem lin))
  let copy (p : P) : Many n P A.j := (f.h k, p)
  have moved {g : GL (Fin n) 𝔸} {y : Frame n} {p q} (e : ∀ c : Chain n, look (view (g • c) 1) (f.h k).1.1 = adelic y • look (view c 1) (f.h k).1.1) (t : (pr q).chain = g • (pr p).chain) :
      view ((copy q).pair pr).chain 1 = adelic y • view ((copy p).pair pr).chain 1 := by simp only [Many.view_eq]; exact (t ▸ e (pr p).chain :)
  have close {p q} (t : Takes pr g p q) (ep : 0 < A.tubes.e (copy p)) (eq : 0 < A.tubes.e (copy q)) : dist (A.tubes.data.g (copy p)) (A.tubes.data.g (copy q)) ≤ θ := by
    have a := A.tubes.data.labelled (copy p) ep
    rw [(alone _).eq_turn S half one (moved there t.1) a (A.tubes.data.labelled (copy q) eq), dist_comm]
    exact S.near _ ((alone (copy p)).le_one a)
  have both p q (t : Takes pr g p q ∨ Takes pr g q p) (ne : (A.patches f).w k p ≠ 0 ∨ (A.patches f).w k q ≠ 0) (ep : 0 < A.tubes.e (copy p)) :
      A.tubes.e (copy p) ≤ A.tubes.e (copy q) + C * (pr p).chain.z + (pr p).chain.zp A.d₀ := by
    have low {p} (ne : (A.patches f).w k p ≠ 0) : dist (A.tubes.data.g (copy p)) std ≤ A.δ / n := (le_div_iff₀' (by linarith)).2 (f.support k _ ne)
    have near : dist (A.tubes.data.g (copy p)) std ≤ θ + A.δ / n := ne.elim (le_add_of_nonneg_of_le pθ.le <| low ·) fun ne =>
      have eq := (A.tubes.data.band (copy q) (f.support k _ ne)).1
      (dist_triangle ..).trans (add_le_add (t.elim (close · ep eq) fun t => (dist_comm ..).trans_le (close t eq ep)) (low ne))
    rw [← ez (copy p), ← show ((copy p).pair pr).chain.zp A.d₀ = (pr p).chain.zp A.d₀ from Chain.smul_fibreWeight ..]
    obtain t | t := t
    · exact tube (copy p) (copy q) S one (moved there t.1) (A.base t.2) ep near
    · exact tube (copy p) (copy q) S' one' (moved home (eq_inv_smul_iff.2 t.1.symm)) (A.base t.2).symm ep near
  refine ⟨⟨C, fun p q t ne => both p q t (.inl ne) (A.tubes.data.band (copy p) (f.support k _ ne)).1⟩, fun {p q} t ep eq => uniform (A.tubes.data.g (copy p))
    (labelled_dist (A.tubes.data.labelled (copy p) ep)) (A.tubes.data.g (copy q)) (labelled_dist (A.tubes.data.labelled (copy q) eq)) ((close t ep eq).trans l₀), fun {u} var => ?_, C, both⟩
  obtain ⟨_, slot, rfl⟩ := MvPolynomial.mem_vars_rename (· ∘ copy) (True.Tubes.polyOf A.u) var
  obtain ⟨s, rfl⟩ := vars_thomPoly (fun s => (A.u s).1) slot
  have unit : (fun p => lag y (view ((copy p).pair pr).chain 1)) ∈ Limit.units P := by
    simp only [Many.view_eq]; exact (Tests.Global.isUnits_look (Tests.Global.isUnits_view U 1) (f.h k).1.1).unit _
  exact ⟨_, Submodule.smul_mem _ (-wt s) unit, fun p q t ep eq =>
    slot_sub R A.real A.timed leaf (p := copy p) (q := copy q) rfl (alone _) S half one mem keeps (moved there t.1) ep eq s⟩

end FormsAsCovers.Summit.Exact
