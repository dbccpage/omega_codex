import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.InvertedUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularPencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.CompleteSpaces

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks Real ZeroObject
open FormsAsCovers.Shear (tw sec natural_sec twAdd)
open Language.Thick (coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {F X Y Z : 𝔸.Mod R} {V W : Spaces R} {θ φ e : ℝ}

theorem exists_sum {ι : Type} (f : ι → (V ⟶ W)) : ∃ (T : _) (m : T ⟶ W), Mono m ∧ (∀ i, ∃ g, g ≫ m = f i) ∧ ∀ {Z} (c : W ⟶ Z), (∀ i, f i ≫ c = 0) → m ≫ c = 0 := by
  obtain ⟨T, m, mono, -, kill, lift⟩ := Wild.exists_subspace (⨆ i, (Wild.onPoints (f i)).range)
  refine ⟨T, m, mono, fun i => lift _ (le_iSup (fun i => (Wild.onPoints (f i)).range) i), fun c z => kill c (iSup_le fun i => LinearMap.range_le_ker_iff.2 ?_)⟩
  rw [← Wild.onPoints_comp, z]; exact congr($((Frame.points R).map_zero ..).hom)

theorem exists_generated (M : GrMod 𝒜 (Spaces R)) {a} (v : V ⟶ M.obj a) :
    ∃ (Z : _) (φ : Z ⟶ M) (u : _), u ≫ φ.app a = v ∧ ∀ b, len (Z.obj b) ≤ reach (v ≫ M.act a b ·) := by
  choose T m _ lift kill using fun b => exists_sum (v ≫ M.act a b ·)
  choose u e using lift
  have step (b c x) : ∃ f, f ≫ m c = m b ≫ M.act b c x := ⟨_, Abelian.monoLift_comp _ _ <| (Category.assoc ..).trans <| kill b _ fun y => by
    rw [← M.act_decompose a b, Category.assoc, M.act_comp_assoc (Subtype.prop _), ← reassoc_of% e]; simp⟩
  choose f comm using step
  refine ⟨⟨T, fun b c => .mk' (f b c) fun _ _ => ?_, fun x n => ?_, fun _ => ?_, fun c y x n => ?_⟩, GrMod.homMk m fun _ _ _ _ => comm .., u a 1, by simpa using e a 1,
    fun b => le_reach fun n _ _ k => ?_⟩
  · exact (cancel_mono (m _)).1 (by simp [comm])
  · exact (cancel_mono (m _)).1 (by simp [comm, M.act_of_ne x n])
  · exact (cancel_mono (m _)).1 (by simp [comm])
  · exact (cancel_mono (m _)).1 (by simp [comm, reassoc_of% comm, M.act_mul c y x n])
  rw [← rank_of_mono (m b), ← Abelian.monoLift_comp n (m b) (kill b _ fun i => by rw [← k]; simp)]; exact rank_comp_le_mid ..

theorem exists_dom {h} (ample : IsAmple A h) (g : G) : ∃ K : ℝ, Dom A (K • h) g := by
  have key g : ∀ᶠ K : ℝ in atTop, K • h - g ∈ A.nef := by
    obtain ⟨⟨c, p, m⟩, d, k⟩ := And.intro ample (A.absorbs g)
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (d / c)] with K a b
    convert add_mem (add_mem (A.nef.smul_mem a m) k) (A.nef.smul_mem (sub_nonneg.2 ((div_le_iff₀ p).1 b)) A.mem) using 1; module
  exact ((key (-g)).and (key g)).exists.imp fun _ k => ⟨by simpa using k.1, k.2⟩

variable [Algebra ℚ R] [NeZero r]

variable (A R) in
def sharp : G → Stability (𝔸.Mod R) := (numbers r).σ { A, c := { R } }

theorem isSharp {h} (ample : IsAmple A h) : IsSharp A h (numbers r).C₀ (numbers r).z (sharp R A h) := ((numbers r).same { A, c := { R } }).1 h ample

theorem le_huge {n : ℕ} (l : n < 10 := by norm_num) : 10 ^ 12 * (numbers r).C ^ n ≤ huge r := by
  have big := (numbers r).big.1
  grw [huge, ← pow_le_pow_right₀ (by linarith) l, pow_succ' _ n]; gcongr

theorem C_pos : 0 < (numbers r).C := (numbers r).big.1.trans_lt' (by norm_num)

theorem huge_pos : 0 < huge r := pow_pos C_pos _

namespace Support
variable (D : Support A)

variable (R) in
def σ : Stability (𝔸.Mod R) := (sharp R A D.h).comap (tw _ _ ((numbers r).o • D.h))

variable (R) in
theorem window : IsWindow A D.h (r + 1) (numbers r).b (numbers r).N (numbers r).C (D.σ R) := (numbers r).window { A, c := { R } } D.moves (isSharp D.ample)

abbrev kind : Kind 𝒜 := { U := D.U, kill := ∅, unit := Chart.u '' D.charts }

variable {D}

theorem Has.loose (x : D.Has X) : D.kind.loose.Has D.h X := ⟨x.1, nofun, Set.forall_mem_image.2 x.2⟩

theorem inv_of (x : D.kind.loose.Has D.h X) : Inv D.charts X := Set.forall_mem_image.1 x.3

theorem turns_of {g} (d : Dom A ((huge r)⁻¹ • D.h) g) : (D.σ R).Turns (D.σ R).toSlicing (tw 𝔸 R g).obj (1 / 2) :=
  ((D.window R).turns (inv_pos.2 huge_pos).le d).mono <| (mul_inv_le_iff₀ huge_pos).2 (by linarith [le_huge (r := r) (n := 1), C_pos (r := r)])

theorem turns {y} (m : y ∈ Chart.u '' D.charts ∪ D.kill) : (D.σ R).Turns (D.σ R).toSlicing (tw 𝔸 R y.g).obj (1 / 2) := turns_of (D.small y m)

theorem Has.gap (t : IsExt X Y Z) (y : D.Has Y) (x : D.kind.loose.Has D.h X) (lo : (D.σ R).below θ X) (hi : (D.σ R).above φ Z) (l : θ + 1 / 2 ≤ φ + π) :
    D.Has X ∧ D.Has Z := by
  have z := x.of_le y.loose fun _ m => m.le₃ t
  obtain ⟨i, q, t⟩ := t
  have key {e g} (o : sec e g Y = 0) (k : (D.σ R).above (φ - 1 / 2) ((tw 𝔸 R g).obj Z)) : sec e g X = 0 ∧ sec e g Z = 0 :=
    ⟨(t.map (tw 𝔸 R g)).cancel_left (lo.perp (k.shift (-1) (θ := θ))) (by rw [← natural_sec, o]; simp),
      t.cancel_right ((lo.shift 1 (θ := θ - π)).perp k) (by rw [natural_sec, o]; simp)⟩
  have kill e m := key (y.kill e m) ((turns (.inr m)).above hi)
  have nil e (m : e ∈ D.nil) : Nil e X.obj ∧ Nil e Z.obj := by
    obtain ⟨⟨n, o⟩, u, mem, nef⟩ := And.intro (nil_iff_sec.1 (y.nil e m)) (D.concave e m)
    have := (inv_of z).isIso (pow_mem mem n)
    exact (key o ((above_tw ((D.window R).up (nsmul_mem nef n)) (hi.of_iso (asIso (sec (u ^ n).cen (u ^ n).g Z)))).of_iso
      (twAdd (by simp [smul_sub]) Z)).mono).imp (nil_iff_sec.2 ⟨n, ·⟩) (nil_iff_sec.2 ⟨n, ·⟩)
  exact ⟨⟨x.1, inv_of x, (kill · · |>.1), (nil · · |>.1)⟩, z.1, inv_of z, (kill · · |>.2), (nil · · |>.2)⟩

variable (D R) in
abbrev cls : Class (𝔸.Mod R) where
  σ := D.σ R
  complete := (D.window R).complete
  T := D.kind.loose.Has D.h
  P := D.Has
  sub := Has.loose
  left t y z := y.of_le z fun _ m => m.le₁ t
  right t x y := x.of_le y fun _ m => m.le₃ t
  cut θ _ y := ((D.window R).loose_cut (Set.forall_mem_image.2 fun c _ => c.nef) ((D.σ R).cuts θ _) y).1
  closed {Y} near := by
    have w := D.window R
    have key (c) (p : 0 < c) (ε) (_ : 0 < ε) : ∃ X, D.kind.loose.Has D.h X ∧ ∀ μ, IsSize μ → (∀ Z, μ Z ≤ c * size D.h Z) → μ Y ≤ μ X + ε := by
      have := C_pos (r := r)
      obtain ⟨X, Z, x, t, l⟩ := near (ε / c / (numbers r).C) (by positivity)
      refine ⟨X, x, fun μ m le => ?_⟩
      grw [t.elim m.le_add m.le₁, le Z, w.le_mass, l]; field_simp; rfl
    have c0 K := cost_twist_constant_pos r K
    refine ⟨tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (thin_nonneg ..), fun ε p => ?_⟩, nofun,
      fun y m => isIso_sec.2 fun a => le_of_forall_gt_imp_ge_of_dense fun ε p => ?_⟩
    · obtain ⟨X, x, l⟩ := key _ (add_pos one_pos (c0 1)) _ (half_pos p)
      filter_upwards [x.1.eventually_lt_const (half_pos p), Ioo_mem_nhdsGT one_pos] with θ k m
      linarith [l _ (isSize_thin ..) (thin_le_size w.ample.nef ((Dom.refl (A.nef.smul_mem m.1.le w.ample.nef)).of_le w.ample.nef m.2.le) D.U)]
    obtain ⟨⟨K, k⟩, K', k'⟩ := And.intro (exists_dom w.ample a) (exists_dom w.ample (a + y.g))
    obtain ⟨X, x, l⟩ := key _ (add_pos (c0 K) (c0 K')) _ p
    grw [l _ (isSize_lossAt ..) fun Z => by grw [lossAt_le, row_le w.ample.nef k, row_le w.ample.nef k', add_mul], isIso_sec.1 (x.3 y m), zero_add]
  zero := have z : D.kind.loose.Has D.h (0 : 𝔸.Mod R) := .zero (isZero_zero _)
    ⟨z.1, inv_of z, fun _ _ => (isZero_zero _).eq_of_src .., fun _ _ => nil_iff_sec.2 ⟨0, (isZero_zero _).eq_of_src ..⟩⟩
  sum {X Y} x y := by
    have z := x.loose.sum y.loose
    have key {e g} (a : sec e g X = 0) (b : sec e g Y = 0) : sec e g (X ⊞ Y) = 0 :=
      biprod.hom_ext' _ _ (by simp [natural_sec _ _ biprod.inl, a]) (by simp [natural_sec _ _ biprod.inr, b])
    have more {e f : Axes.Form 𝒜} {X : 𝔸.Mod R} (a : sec e.cen e.g X = 0) (d : e ∣ f) : sec f.cen f.g X = 0 := by
      simpa using kills_iff.1 ((kills_iff (f := 𝟙 X)).2 (by simpa) |>.of_dvd d)
    refine ⟨z.1, inv_of z, fun e m => key (x.3 e m) (y.3 e m), fun e m => ?_⟩
    obtain ⟨⟨n, a⟩, k, b⟩ := And.intro (nil_iff_sec.1 (x.4 e m)) (nil_iff_sec.1 (y.4 e m))
    exact nil_iff_sec.2 ⟨n + k, key (more a (pow_dvd_pow _ (by omega))) (more b (pow_dvd_pow _ (by omega)))⟩
  gap := Has.gap

variable {i : X ⟶ Y} {q : Y ⟶ Z}

theorem inv_sub {σ : Stability (𝔸.Mod R)} {𝒰 : Set (Chart A)} (turns : ∀ c ∈ 𝒰, σ.Turns σ.toSlicing (tw 𝔸 R c.u.g).obj (1 / 2)) (t : IsTri i q) (y : Inv 𝒰 Y)
    (lo : σ.below (1 / 5) X) (hi : σ.above (-(7 / 4)) Z) (z : ∀ f : Frac A, f.1 ∈ 𝒰 → i ≫ frac f Y ≫ q = 0) : Inv 𝒰 X := fun c m => c.isIso fun k => by
  have := pi_gt_three
  obtain ⟨e, h⟩ := t.lift (i ≫ frac ⟨c, k⟩ Y) (by simpa using z ⟨c, k⟩ m)
  refine ⟨e, (t.map (tw 𝔸 R c.u.g)).cancel_left (lo.perp (((turns c m).above hi).shift (-1) (θ := 1 / 5))) ?_⟩
  rw [Category.assoc, ← natural_sec _ _ i, ← natural_sec _ _ i, reassoc_of% h]; exact i ≫= y.frac_sec (f := ⟨c, k⟩) m

theorem loose_sub (t : IsExt X Y Z) (y : D.Has Y) (x : Inv D.charts X) (lo : (D.σ R).below (1 / 5) X) (hi : (D.σ R).above (-(7 / 4)) Z) :
    D.kind.loose.Has D.h X := ⟨y.loose.thick_below D.ample.nef ((D.window R).cut t lo.mono hi), nofun, Set.forall_mem_image.2 x⟩

variable (D) in
abbrev act (Y : 𝔸.Mod R) (i : Arrows D.charts) := arrowOp ((r + 1) • D.h) ((numbers r).b • D.h) Y i.1

theorem exists_closure (y : (D.cls R).Has Y) (v : V ⟶ (At 𝔸 R ((r + 1) • D.h)).obj Y) : ∃ (T : _) (g : V ⟶ T) (m : _), g ≫ m = v ∧
    Among (m ≫ (coh 0 Y).act _ _ ·) (v ≫ D.act Y ·) ∧ ∃ S : Sub (D.σ R) (At 𝔸 R ((r + 1) • D.h)) m, Spans (D.σ R) _ S.w ∧ (D.cls R).T S.A ∧
      (D.cls R).Spans _ (g ≫ S.w) := by
  have row := (D.window R).isRow (nef_sub D.ample.nef (D.window R).order.2.1)
  obtain ⟨T, m, _, lift, kill⟩ := exists_sum fun l : {l : List (Frac A) // ∀ f ∈ l, f.1 ∈ D.charts} => v ≫ (At 𝔸 R _).map (fracs l.1 Y)
  choose g e using lift
  have first : g ⟨[], nofun⟩ ≫ m = v := by simp [e, fracs]
  obtain ⟨S, spans⟩ := row.exists_span (D.window R).complete y.1 m
  have inv := inv_sub (fun c m => turns (.inl ⟨c, m, rfl⟩)) S.tri y.2.inv S.below S.above fun f mem => spans S.above _ <| by
    rw [Functor.map_comp, reassoc_of% S.fac]
    refine kill _ fun l => ?_
    have more (l : List (Frac A)) : fracs (l ++ [f]) Y = fracs l Y ≫ frac f Y := l.rec (by simp [fracs]) fun _ _ ih => (_ ≫= ih).trans (Category.assoc ..).symm
    simpa [reassoc_of% e, more] using g ⟨l.1 ++ [f], List.forall_mem_append.2 ⟨l.2, by simpa⟩⟩ ≫= S.kill
  refine ⟨T, _, m, first, fun _ γ z x => (Category.assoc ..).trans (kill _ fun l => by simpa [arrowOp] using z ⟨(x, l.1), l.2⟩), S, spans,
    loose_sub S.tri.isExt y.2 inv S.below S.above, fun X x hi p z => spans hi p ?_⟩
  have := row.mono S.tri S.above.mono
  refine zero_of_comp_mono (pushout.inr ((At 𝔸 R _).map S.i) ((At 𝔸 R _).map p)) ?_
  rw [Category.assoc, ← pushout.condition, reassoc_of% S.fac]
  refine kill _ fun l => ?_
  have a := (At 𝔸 R ((r + 1) • D.h)).congr_map (inv.naturals y.2.inv S.i l.2); have b := (At 𝔸 R ((r + 1) • D.h)).congr_map (inv.naturals (inv_of x) p l.2)
  simp only [cohMap_comp, GrMod.comp_app, Category.assoc] at a b z ⊢
  rw [← first, Category.assoc, ← reassoc_of% S.fac, reassoc_of% a, pushout.condition, ← reassoc_of% b, reassoc_of% z, zero_comp]

theorem key (y : (D.cls R).Has Y) {v : V ⟶ (At 𝔸 R ((r + 1) • D.h)).obj Y} (spans : (D.cls R).Spans _ v) (p : Y ⟶ F) (hi : (D.σ R).above (-2) F)
    (reg : ∀ n ∈ Finset.Icc 1 (numbers r).N, irreg F (n • D.h) ≤ e) : ∃ (O : _) (j : O ⟶ Y), (D.σ R).below (-(7 / 4)) (cone j) ∧
      (D.σ R).mass (cone (j ≫ p)) ≤ (numbers r).C * (reach (v ≫ D.act Y ·) - len ((coh 0 F).obj ((numbers r).b • D.h)) +
        ((numbers r).C + 1) * (len ((coh 0 F).obj ((r + 1) • D.h)) - rank (v ≫ (At 𝔸 R _).map p) + e)) := by
  have w := D.window R
  have e0 := (Frame.irreg_nonneg ..).trans (reg 1 (Finset.mem_Icc.2 (by have := w.order; omega)))
  obtain ⟨T, g, m, rfl, among, S, strong, x, -⟩ := exists_closure y v
  have z := spans ((D.cls R).right S.tri.isExt x y.unit) S.above S.q (by rw [Category.assoc, S.kill, comp_zero])
  obtain ⟨s, split⟩ := S.tri.lift (𝟙 _) (by simpa)
  obtain ⟨Z, φ, u, rfl, le⟩ := exists_generated (coh 0 Y) m
  replace le := (le _).trans among.le
  generalize hd : len ((coh 0 F).obj ((r + 1) • D.h)) - rank ((g ≫ u ≫ φ.app _) ≫ (At 𝔸 R _).map p) + e = d
  have ed : e ≤ d := by linarith [rank_le_tgt ((g ≫ u ≫ φ.app _) ≫ (At 𝔸 R _).map p)]
  have key {x} (l : d ≤ x) := w.key (η := x) φ p (fun n m => by linarith only [reg n m, ed, l]) (by
    have := rank_comp_le_right (g ≫ u) (φ.app _ ≫ (cohMap p).app _)
    simp only [Category.assoc] at hd this; linarith only [this, hd, l, e0])
  have later := (key le_rfl).1; have := mul_nonneg (C_pos (r := r)).le (e0.trans ed)
  obtain ⟨O, j, z, low, near⟩ := (key (x := reach ((g ≫ u ≫ φ.app _) ≫ D.act Y ·) - len ((coh 0 F).obj ((numbers r).b • D.h)) + ((numbers r).C + 1) * d)
    (by linarith only [later, le])).2 y.1.1.mono hi (by linarith only [le, this, e0, ed])
  refine ⟨O, j, Spans.below (H := At 𝔸 R _) (v := φ.app _) (fun X hi q z => ?_) (tri_cone j) low.mono z, near⟩
  simpa [reassoc_of% split] using s ≫= strong hi (S.i ≫ q) (by rw [Functor.map_comp, reassoc_of% S.fac, z, comp_zero])

variable (D R) in
abbrev rule : Rule (𝔸.Mod R) (Spaces R) (Arrows D.charts) where
  toClass := D.cls R
  A := At 𝔸 R ((r + 1) • D.h)
  B := At 𝔸 R ((numbers r).b • D.h)
  act := D.act
  first := (D.window R).isRow (nef_sub D.ample.nef (D.window R).order.2.1)
  second := (D.window R).isRow (by simp)
  natural y z f i := by
    simp only [arrowOp, Category.assoc]
    simp only [(cohMap f).comm, ← GrMod.comp_app_assoc, ← cohMap_comp, (inv_of y).naturals (inv_of z) f i.2]
  span v y := let ⟨_, g, _, e, _, S, _, k⟩ := exists_closure y v; ⟨⟨S.tri, S.below, S.above, g ≫ S.w, by rw [Category.assoc, S.fac, e]⟩, k⟩
  K := 10 ^ 9 * (numbers r).C
  pos := by have := C_pos (r := r); positivity
  bounded {Y _ v} y spans := by
    have z a : len ((coh 0 (0 : 𝔸.Mod R)).obj a) = 0 := ((len_le_row ..).trans (isSize_row a).zero.le).antisymm (len_nonneg _)
    obtain ⟨O, j, low, le⟩ := key (e := 0) y spans (0 : Y ⟶ 0) (.zero (isZero_zero _)) fun n _ => (irreg_le_row ..).trans (isSize_row _).zero.le
    have m := (D.σ R).isNorm.le₁ (ext_cone (j ≫ (0 : Y ⟶ 0)))
    grw [le, (D.σ R).mass_eq_zero.2 (isZero_zero _)] at m
    simp only [z, cohMap_zero, GrMod.zero_app, comp_zero, RamanujanBound.rank_zero] at m
    grw [hi_ext _ (ext_cone j) (-(7 / 4)) (-(17 / 10)), (D.σ R).mass_hi_eq_zero.2 low, (D.σ R).mass_hi_le]
    linarith [(D.σ R).mass_nonneg O]

theorem regular (has : D.Has F) (narrow : (D.σ R).Between (-(1 / 5)) (1 / 5) F) (reg : ∀ n ∈ Finset.Icc 1 (numbers r).N, irreg F (n • D.h) ≤ e) :
    (D.rule R).Regular F e := by
  have w := D.window R; have one := w.one_le
  have e0 := (Frame.irreg_nonneg ..).trans (reg 1 (Finset.mem_Icc.2 (by have := w.order; omega)))
  refine ⟨narrow, has, fun {_ _ v} p y spans => ?_, fun Q => ?_⟩
  · obtain ⟨O, j, low, le⟩ := key y spans p narrow.1.mono reg
    have d := add_nonneg (sub_nonneg.2 (rank_le_tgt (v ≫ (At 𝔸 R _).map p))) e0
    have c := mul_nonneg (C_pos (r := r)).le d
    exact ⟨O, j, low, by dsimp only at *; linarith [mul_le_mul_of_nonneg_right one c]⟩
  have p := rank_nonneg ((cohMap Q.q).app ((r + 1) • D.h))
  have := w.quot_le Q.tri Q.sub.1.2 narrow.1.mono Q.has.1.1 (fun n m => le_add_of_nonneg_of_le p (reg n m)) (le_add_of_nonneg_right e0)
  dsimp only at *; linarith [(D.σ R).mass_nonneg Q.M]

end Support
end FormsAsCovers.Summit.Far.Lift
