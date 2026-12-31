import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GraphAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Summit.Far.Lift.Bridge (graphActionConstant le_rule_const_mul)
open scoped Grand.GradedComplexes ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Wider.Bridge A} {F Y : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w e γ : ℝ}
  {V V' : Big.{1}} {Θ : (β.far.cls R).prop.FullSubcategory ⥤ V.V} {X X' : Ops (Sym A) (Spaces R)}

variable {b b' : β.ApproximatingChartedClass T w} {U W : Spaces R} {p : U ⟶ X.obj} {p' : U ⟶ X'.obj}

namespace ApproximatingChartedClass.End
variable (E : b.End e X)

variable (h : IsHeart T w Θ) {O : (β.far.cls R).prop.FullSubcategory} (f : O ⟶ b.toFar.obj E.F) {v : U ⟶ (β.far.rule R).A.obj O.1}
  (fac : v ≫ (β.far.rule R).A.map f.hom = p ≫ E.fst)
include h fac

theorem len_coker_le : len (cokernel (Θ.map f)) ≤ graphActionConstant r * (len X.obj - rank p + 2 * e) := (h.coker f).trans_le <| Class.corank_le E.F.2.far fun Q z => by
  have := (β.far.rule R).pos
  refine (E.far.quot_le h.1 Q (v := p ≫ E.fst) (by simp [← fac, ← GrMod.comp_app, ← cohMap_comp, z])).trans ?_
  grw [E.le_rank, ← (le_rule_const_mul (R := R) β.far (by linarith [rank_le_tgt p, E.near.nonneg])).2.1]; linarith

theorem isoError_le (spans : (β.far.cls R).Spans _ v) (onto : len X.obj - rank p ≤ 3 * e)
    (width : reach (v ≫ (β.far.rule R).act O.1 ·) - len ((β.far.rule R).B.obj E.F.1) ≤ 5 * e) : isoError (Θ.map f) ≤ 20 * graphActionConstant r * e := by
  have := (β.far.rule R).pos; have : 0 ≤ graphActionConstant r := sq_nonneg _
  have c := E.len_coker_le h f fac
  have l := (h.len_eq O).trans_le (Class.corank_le O.2 fun Q _ => E.far.ν_quot_le h.1 f.hom O.2 spans Q)
  grw [fac, E.le_rank, onto, width] at l; grw [onto, len_cokernel] at c
  obtain ⟨-, t₂, t₃⟩ := le_rule_const_mul (R := R) β.far E.near.nonneg
  linarith only [isoError_eq (Θ.map f), c, l, t₂, t₃, show (β.far.rule R).ν (β.low T w) E.F.1 ≤ _ from h.le_len (b.toFar.obj E.F)]

end ApproximatingChartedClass.End

structure IsRoof (E : b.End e X) (E' : b'.End e X') (p : U ⟶ X.obj) (p' : U ⟶ X'.obj) : Prop where
  left : isoError p ≤ e
  right : isoError p' ≤ e
  out : ∃ (W : _) (k : W ⟶ U), len U ≤ rank k + e ∧
    (β.far.rule R).width (((k ≫ p) ≫ E.fst) ≫ β.far.act _ ·) ((k ≫ p') ≫ E'.fst) ≤ min (rank (X.e .row)) (rank (X'.e .row)) + e

theorem exists_roof_isoError_le_global (h : IsHeart T w Θ) (E : b.End e X) (E' : b'.End e X') (tie : IsRoof E E' p p') :
    ∃ (W : _) (k : W ⟶ U) (O : _) (v : _) (f : O ⟶ b.toFar.obj E.F) (f' : O ⟶ b'.toFar.obj E'.F), len U ≤ rank k + 2 * e ∧
      v ≫ (β.far.rule R).A.map f.hom = (k ≫ p) ≫ E.fst ∧ v ≫ (β.far.rule R).A.map f'.hom = (k ≫ p') ≫ E'.fst ∧
      isoError (Θ.map f) ≤ 20 * graphActionConstant r * e ∧ isoError (Θ.map f') ≤ 20 * graphActionConstant r * e := by
  obtain ⟨W, k, big, wide⟩ := tie.3
  obtain ⟨Q, v, spans, e₁, e₂, width⟩ := Scene.exists_graph (s := (β.far.rule R).toScene) ((k ≫ p) ≫ E.fst) ((k ≫ p') ≫ E'.fst) E.F.2.far E'.F.2.far
  replace width : reach (v ≫ (β.far.rule R).act _ ·) ≤ _ := width.trans_le wide
  have e0 := E.near.nonneg
  have onto {Z} (q : U ⟶ Z) (l : isoError q ≤ e) : len Z - rank (k ≫ q) ≤ 3 * e := by linarith only [l, big, rank_sylvester k q, isoError_eq q, rank_le_src q, e0]
  have row {b : β.ApproximatingChartedClass T w} {X} (E : b.End e X) : rank (X.e .row) ≤ len ((β.far.rule R).B.obj E.F.1) + e :=
    E.near.inj.trans (add_le_add ((rank_le_tgt _).trans (len_congr (asIso (b.cross (numbers r).b E.F.1))).le) le_rfl)
  exact ⟨_, k, ⟨_, Q.sub⟩, v, ObjectProperty.homMk (Q.i ≫ biprod.fst), ObjectProperty.homMk (Q.i ≫ biprod.snd), by linarith only [big, e0], e₁, e₂,
    E.isoError_le h _ e₁ spans (onto p tie.1) (by grw [width, min_le_left, row E]; linarith only [e0]),
    E'.isoError_le h _ e₂ spans (onto p' tie.2) (by grw [width, min_le_right, row E']; linarith only [e0])⟩

theorem exists_ends (h : IsHeart T w Θ) (o : b.Over Θ) (o' : b'.Over Θ) (E : b.End e X) (E' : b'.End e X') (pos : 0 < e)
    (tie : IsRoof E E' p p') : ∃ (Z : V.V) (q : Z ⟶ _) (q' : Z ⟶ _), isoError q ≤ 40 * graphActionConstant r * e ∧ isoError q' ≤ 40 * graphActionConstant r * e ∧
      ∀ {P P'} (x y : P ⟶ X) (x' y' : P' ⟶ X'), isoError x.f ≤ e → isoError x'.f ≤ e →
        (b.K.rule R).width ((x.f ≫ E.fst) ≫ b.K.act _ ·) (y.f ≫ E.fst) ≤ rank (P.e .row) + 2 * e →
        (b'.K.rule R).width ((x'.f ≫ E'.fst) ≫ b'.K.act _ ·) (y'.f ≫ E'.fst) ≤ rank (P'.e .row) + 2 * e → Keeps p p' x.f y.f x'.f y'.f e → Keeps q q' (o.H.map ((pencil _).map x))
        (o.H.map ((pencil _).map y)) (o'.H.map ((pencil _).map x')) (o'.H.map ((pencil _).map y')) (144 * graphActionConstant r * e) := by
  obtain ⟨⟨W, k, O, v, f, f', big, e₁, e₂, l₁, l₂⟩, ⟨α, l₃, c⟩, α', l₄, c'⟩ := And.intro (exists_roof_isoError_le_global h E E' tie) (And.intro (E.exists_map h o) (E'.exists_map h o'))
  have t0 : 0 ≤ graphActionConstant r := sq_nonneg _
  have more : 15 * graphActionConstant r * e ≤ 20 * graphActionConstant r * e := by gcongr; norm_num
  obtain ⟨Z, q, q', m₁, m₂, last⟩ := exists_chain l₁ l₂ (l₃.trans more) (l₄.trans more)
  refine ⟨Z, q, q', by linarith only [m₁], by linarith only [m₂], fun x z x' z' i i' wide wide' ⟨U₀, k₀, n₀, m, m', a₁, a₂, a₃, a₄, big₀⟩ => ?_⟩
  obtain ⟨U₁, k₁, n₁, u₁, big₁⟩ := exists_pull k₀ k
  obtain ⟨U₂, k₂, n₂, u₂, big₂⟩ := exists_pull (k₁ ≫ n₀) k
  obtain ⟨Q, y, spans, y₁, y₂, -⟩ := Scene.exists_graph (s := (β.far.rule R).toScene) (k₂ ≫ n₁ ≫ v) (n₂ ≫ v) O.2 O.2
  let g : ⟨_, Q.sub⟩ ⟶ O := ObjectProperty.homMk (Q.i ≫ biprod.fst); let g' : ⟨_, Q.sub⟩ ⟶ O := ObjectProperty.homMk (Q.i ≫ biprod.snd)
  have fac {F Z} {f : O ⟶ F} {p : U ⟶ Z} {φ} (e : v ≫ (β.far.rule R).A.map f.hom = (k ≫ p) ≫ φ) :
      y ≫ (β.far.rule R).A.map (g.hom ≫ f.hom) = (k₂ ≫ k₁ ≫ k₀ ≫ p) ≫ φ ∧ y ≫ (β.far.rule R).A.map (g'.hom ≫ f.hom) = (k₂ ≫ k₁ ≫ n₀ ≫ p) ≫ φ := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc y, ← Category.assoc y]
    exact ⟨(y₁ =≫ _).trans (by simp only [Category.assoc, e, reassoc_of% u₁]), (y₂ =≫ _).trans (by simp only [Category.assoc, e, reassoc_of% u₂])⟩
  replace c := c x z (k₂ ≫ k₁ ≫ m) (g ≫ f) (g' ≫ f) i wide spans ((fac e₁).1.trans (by simp only [a₁, Category.assoc])) ((fac e₁).2.trans (by simp only [a₂, Category.assoc]))
  replace c' := c' x' z' (k₂ ≫ k₁ ≫ m') (g ≫ f') (g' ≫ f') i' wide' spans ((fac e₂).1.trans (by simp only [a₃, Category.assoc]))
    ((fac e₂).2.trans (by simp only [a₄, Category.assoc]))
  have onto := E.len_coker_le h (g ≫ f) (fac e₁).1
  simp only [Θ.map_comp] at c c'
  refine (last c c').mono ?_
  rw [len_cokernel, Θ.map_comp] at onto; rw [len_cokernel]
  grw [rank_le_tgt (_ ≫ _), len_cokernel] at big₁ big₂
  have l : len X.obj - rank (k₂ ≫ k₁ ≫ k₀ ≫ p) ≤ 6 * e := by
    linarith only [big, big₀, big₁, big₂, rank_sylvester k₀ p, rank_sylvester k₁ (k₀ ≫ p), rank_sylvester k₂ (k₁ ≫ k₀ ≫ p), isoError_eq p, rank_le_src p, tie.1]
  linarith only [onto, mul_le_mul_of_nonneg_left l t0]

theorem exists_trim {D : Support A} (n : D.Near X.e F e) : ∃ m : D.Near X.e ((D.σ R).lo (1 / 5) ((D.σ R).hi (-(1 / 5)) F)) (3 * (numbers r).C ^ 3 * e),
    m.fst ≫ (cohMap ((D.σ R).loι ..)).app _ = n.fst ≫ (cohMap ((D.σ R).hiπ ..)).app _ ∧
      IsIso ((cohMap ((D.σ R).loι (1 / 5) ((D.σ R).hi (-(1 / 5)) F))).app ((numbers r).b • D.h)) := by
  have w := D.window R; have e0 := n.nonneg; have c0 := C_pos (r := r); have order := w.order
  have t := (D.σ R).isTri (-(1 / 5)) F; have t' := (D.σ R).isTri (1 / 5) ((D.σ R).hi (-(1 / 5)) F)
  have small {Y : 𝔸.Mod R} (m : (D.σ R).mass Y ≤ (numbers r).C * e) {k} (l : k ≤ (numbers r).N) : Tests.Mods.row Y (k • D.h) ≤ (numbers r).C ^ 3 * e := by
    have := cost_twist_constant_pos r (numbers r).N
    grw [w.row_le l, m, (numbers r).big.2]; linarith
  have lo := @small _ (w.lo_le fun k m => neg_le_irreg.trans (n.reg k m))
  have hi := @small ((D.σ R).hi (1 / 5) ((D.σ R).hi (-(1 / 5)) F)) <| (w.hi_le fun k m => pos_le_irreg.trans (n.reg k m)).trans'
    ((D.σ R).isNorm.iso ((D.σ R).hiHiIso (by norm_num) F)).le
  have big : e ≤ (numbers r).C ^ 3 * e := le_mul_of_one_le_left e0 (one_le_pow₀ w.one_le)
  have has := ((D.cls R).mem_cut (1 / 5) ((D.cls R).mem_cut (-(1 / 5)) n.has).2).1
  have iso {k} (l : k ≤ (numbers r).b) : IsIso ((cohMap ((D.σ R).loι (1 / 5) ((D.σ R).hi (-(1 / 5)) F))).app (k • D.h)) := by
    have row := w.isRow (nef_sub D.ample.nef l)
    have := row.mono t' ((D.σ R).above_hi ..).mono
    exact isIso_of_mono_of_len_le _ (by grw [len_tri t', rank_le_src, rank_le_tgt, row.zero ((D.σ R).above_hi ..), add_zero])
  have := iso order.2.1; have := iso le_rfl
  have onto {k} (l : k ≤ (numbers r).N) {V} (v : V ⟶ _) (h : len (cokernel v) ≤ e) (j) [IsIso j] :
      len (cokernel (v ≫ (cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app (k • D.h) ≫ inv (X := (coh 0 ((D.σ R).lo (1 / 5) ((D.σ R).hi (-(1 / 5)) F))).obj (k • D.h)) j)) ≤
        3 * (numbers r).C ^ 3 * e := by
    rw [len_cokernel, ← Category.assoc, rank_comp_mono, len_congr (asIso j)] at *
    linarith only [h, big, e0, rank_sylvester v ((cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app _), coker_le t (k • D.h), (len_le_row 1 ..).trans (lo l)]
  refine ⟨⟨n.fst ≫ (cohMap ((D.σ R).hiπ ..)).app _ ≫ inv ((cohMap ((D.σ R).loι ..)).app _), n.snd ≫ (cohMap ((D.σ R).hiπ ..)).app _ ≫ inv ((cohMap ((D.σ R).loι ..)).app _),
    has, fun k m => ?_, (reassoc_of% n.row) _, fun x => ?_, fun f m => ?_, ⟨onto (by omega) _ n.onto.1 _, onto order.2.2 _ n.onto.2 _⟩, ?_⟩, by simp, iso le_rfl⟩
  · have l := (Finset.mem_Icc.1 m).2
    grw [(irreg_near t'.isExt _).2, (irreg_near t.isExt.rot _).1, Tests.Mods.row_shift, n.reg k m, lo l, hi l]; linarith only [big]
  · rw [reassoc_of% n.sec, ← cancel_mono ((cohMap ((D.σ R).loι ..)).app _)]; simp [GrMod.Hom.comm, GrMod.Hom.comm_assoc]
  · rw [← Category.assoc, n.frac_eq_assoc m, ← has.inv.frac_act m]
    refine (eq_whisker ?_ _).trans (Category.assoc ..)
    have k := ((D.cls R).mem_cut (-(1 / 5)) n.has).2.inv
    rw [← cancel_mono ((cohMap ((D.σ R).loι ..)).app _)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← GrMod.comp_app, ← cohMap_comp, ← has.inv.natural k _ m, ← n.has.inv.natural k _ m]
    simp
  rw [← Category.assoc, rank_comp_mono]
  linarith only [n.inj, big, e0, rank_sylvester n.snd ((cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app _), len_tri t ((numbers r).b • D.h),
    ((rank_le_src ((cohMap ((D.σ R).loι (-(1 / 5)) F)).app _)).trans (len_le_row ..)).trans (lo order.2.2)]

theorem arrow_natural {𝒰 : Set (Chart A)} {a c} (x : Inv 𝒰 F) (y : Inv 𝒰 Y) (f : F ⟶ Y) (i : Arrows 𝒰) :
    (cohMap f).app a ≫ arrowOp a c Y i.1 = arrowOp a c F i.1 ≫ (cohMap f).app c := by
  simp only [arrowOp, Category.assoc]
  simp only [(cohMap f).comm, ← GrMod.comp_app_assoc, ← cohMap_comp, x.naturals y f i.2]

variable {I : Type} {ι ι' : Sym A → I} {Z Z' : Ops I (Spaces R)}

variable (b ι Z γ) in
structure ApproximatingChartedClass.Good where
  F : 𝔸.Mod R
  near : b.D.Near ((reads ι _).obj Z).e F γ
  inv : Inv b.charts F
  far : β.far.Has F
  small : w * size b.D.h F ≤ γ
  graph {P : Ops I (Spaces R)} (x y : P ⟶ Z) : letI u := near.fst ≫ b.cross (r + 1) F
    (b.K.rule R).width ((x.f ≫ u) ≫ b.K.act F ·) (y.f ≫ u) ≤ rank (P.e (ι .row)) + γ

abbrev ApproximatingChartedClass.Good.fst (g : b.Good γ ι Z) := g.near.fst ≫ b.cross (r + 1) g.F

theorem ApproximatingChartedClass.Good.exists_end (g : b.Good γ ι Z) (pos : 0 ≤ w) : ∃ (E : b.End (3 * (numbers r).C ^ 3 * γ) ((reads ι _).obj Z)) (ρ : _),
    ∀ i, E.fst ≫ b.K.act _ i = (g.fst ≫ b.K.act _ i) ≫ ρ := by
  obtain ⟨F, n, inv, far, small, _⟩ := g
  obtain ⟨m, eq, iso⟩ := exists_trim n
  have has : b.J.Has F := ⟨n.has.1, inv, n.has.3, n.has.4⟩
  have cut {Y : 𝔸.Mod R} θ (y : b.J.Has Y) (far : β.far.Has Y) : β.far.Has ((b.D.σ R).lo θ Y) ∧ β.far.Has ((b.D.σ R).hi θ Y) :=
    have k := (b.J.cls R).mem_cut θ y
    have t : (β.far.σ R).Cuts θ _ Y _ := ⟨(b.D.σ R).isExt θ Y, (angles (s := b.toLocalClassWithCharts) k.1.inv _).1.2 ((b.D.σ R).below_lo ..),
      (angles (s := b.toLocalClassWithCharts) k.2.inv _).2.2 ((b.D.σ R).above_hi ..)⟩
    far.gap t.1 ((β.far.window R).loose_cut (Set.forall_mem_image.2 fun c _ => c.nef) t far.loose).1 t.2 t.3 (by linarith [Real.pi_gt_three])
  have narrow := ((b.D.σ R).above_hi (-(1 / 5)) F).between_lo (1 / 5)
  have both : b.Both _ := ⟨⟨narrow.mono, ((b.J.cls R).mem_cut _ ((b.J.cls R).mem_cut _ has).2).1⟩, (cut _ ((b.J.cls R).mem_cut _ has).2 (cut _ has far).2).1⟩
  have mid := ((b.J.cls R).mem_cut (-(1 / 5)) has).2.inv
  have : IsIso ((cohMap ((b.D.σ R).loι (1 / 5) ((b.D.σ R).hi (-(1 / 5)) F))).app ((numbers r).b • β.far.h)) :=
    @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (isIso_cross both.inv (numbers r).b) (IsIso.comp_isIso' iso (isIso_cross (s := b.toLocalClassWithCharts) mid (numbers r).b)) (cross_comm b.toLocalClassWithCharts ..)
  refine ⟨⟨⟨_, both⟩, m, narrow, both.ν_sub.trans_le ?_⟩, (cohMap ((b.D.σ R).hiπ ..)).app _ ≫ CategoryTheory.inv ((cohMap ((b.D.σ R).loι ..)).app _), fun i => ?_⟩
  swap
  · rw [← Category.assoc _ _ (CategoryTheory.inv _), IsIso.eq_comp_inv]
    simp only [End.fst, Good.fst, Support.act, Category.assoc]
    rw [← arrow_natural (b.inv_own_of_inv_charts both.inv) (b.inv_own_of_inv_charts mid) _ i, ← arrow_natural (b.inv_own_of_inv_charts inv) (b.inv_own_of_inv_charts mid) _ i, cross_comm_assoc, cross_comm_assoc, reassoc_of% eq]
  have c0 := C_pos (r := r); have k := b.D.window R; have := n.nonneg
  grw [le_of_abs_le (b.close both.near.2 both.inv both.2), k.le_mass, le_of_abs_le (b.D.abs_lean_le _), (b.D.σ R).mass_lo_le, (b.D.σ R).mass_hi_le, k.mass_le, graphActionConstant]
  linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (numbers r).C), show 0 ≤ (numbers r).C ^ 2 * γ by positivity,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k.one_le (show 2 ≤ 5 by omega)) this]

def _root_.FormsAsCovers.Summit.Far.Lift.Wider.Joins (c c' : Ops I (Spaces R) → ℝ) (Z Z' : Ops I (Spaces R)) (p : U ⟶ Z.obj) (p' : U ⟶ Z'.obj) (γ δ : ℝ) : Prop :=
  ∃ (V : Big.{1}) (H H' : Ops I (Spaces R) ⥤ V.V), Lifts H c ∧ Lifts H' c' ∧ ∃ (W : V.V) (q : W ⟶ H.obj Z) (q' : W ⟶ H'.obj Z'), isoError q ≤ δ ∧ isoError q' ≤ δ ∧
    ∀ {P P'} (f g : P ⟶ Z) (f' g' : P' ⟶ Z'), isoError f.f ≤ γ → isoError f'.f ≤ γ → Keeps p p' f.f g.f f'.f g'.f γ → Keeps q q' (H.map f) (H.map g) (H'.map f') (H'.map g') δ

theorem reach_pair_le {κ : Type} {S S' K K' L L' M M' N N' : Spaces R} {f : κ → (K ⟶ M)} {f' : κ → (K' ⟶ M')} {g : κ → (L ⟶ N)} {g' : κ → (L' ⟶ N')} {s : S ⟶ K} {s' : S' ⟶ K'}
    {t t' ρ ρ'} (a : ∀ i, s ≫ f i = (t ≫ g i) ≫ ρ) (a' : ∀ i, s' ≫ f' i = (t' ≫ g' i) ≫ ρ') (p : U ⟶ S) (p' : U ⟶ S') :
    (reach fun i => biprod.lift ((p ≫ s) ≫ f i) ((p' ≫ s') ≫ f' i)) ≤ reach fun i => biprod.lift ((p ≫ t) ≫ g i) ((p' ≫ t') ≫ g' i) :=
  le_of_eq_of_le (congrArg reach (funext fun i => by apply biprod.hom_ext <;> simp [a, a'])) (reach_comp_le _ (biprod.map ρ ρ'))

section
variable {x : b.Good γ ι Z} {x' : b'.Good γ ι' Z'} {E : b.End e ((reads ι _).obj Z)} {E' : b'.End e ((reads ι' _).obj Z')}

theorem ApproximatingChartedClass.Good.graph_le {ρ} (a : ∀ i, E.fst ≫ b.K.act _ i = (x.fst ≫ b.K.act _ i) ≫ ρ) (le : γ ≤ 2 * e) {P} (f g : P ⟶ Z) :
    (b.K.rule R).width ((((reads ι _).map f).f ≫ E.fst) ≫ b.K.act _ ·) (((reads ι _).map g).f ≫ E.fst) ≤ rank (((reads ι _).obj P).e .row) + 2 * e := by
  have k := reach_pair_le a a f.f g.f
  exact (k.trans (x.graph f g)).trans (add_le_add le_rfl le)

theorem ApproximatingChartedClass.Good.width_le {ρ ρ'} (a : ∀ i, E.fst ≫ b.K.act _ i = (x.fst ≫ b.K.act _ i) ≫ ρ) (a' : ∀ i, E'.fst ≫ b'.K.act _ i = (x'.fst ≫ b'.K.act _ i) ≫ ρ')
    (p : U ⟶ Z.obj) (p' : U ⟶ Z'.obj) : (β.far.rule R).width ((p ≫ E.fst) ≫ β.far.act _ ·) (p' ≫ E'.fst) ≤ (β.far.rule R).width ((p ≫ x.fst) ≫ β.far.act _ ·) (p' ≫ x'.fst) := by
  have k := reach_pair_le (f := β.far.act _) (f' := β.far.act _) (g := β.far.act _) (g' := β.far.act _) (s := E.fst) (s' := E'.fst) (t := x.fst) (t' := x'.fst) (ρ := ρ) (ρ' := ρ')
    (fun i => a ⟨i.1, fun f m => b.sub' (i.2 f m)⟩) (fun i => a' ⟨i.1, fun f m => b'.sub' (i.2 f m)⟩) p p'
  exact k

end

theorem ApproximatingChartedClass.Over.reads (o : b.Over Θ) (ι : Sym A → I) : Lifts (reads ι _ ⋙ pencil _ ⋙ o.H) fun X => b.D.length b.t ((reads ι _).obj X) :=
  have l : Lifts (pencil _ ⋙ o.H) (b.D.length b.t) := (Rule.isSylvester (s := b.D.rule R) b.test.cls).lifts_comp o.lifts (pencil _)
  b.test.isSylvester.lifts_comp l (Wider.reads ι _)

theorem joins_lifts_of_related {p : U ⟶ Z.obj} {p' : U ⟶ Z'.obj} (test : β.far.IsTest T) (small : w ∈ Set.Icc 0 (huge r)⁻¹) (pos : 0 < γ) (x : b.Good (10 * γ) ι Z)
    (x' : b'.Good (10 * γ) ι' Z') (left : isoError p ≤ γ) (right : isoError p' ≤ γ) (k : W ⟶ U) (large : len U ≤ rank k + 10 * γ)
    (wide : (β.far.rule R).width (((k ≫ p) ≫ x.fst) ≫ β.far.act _ ·) ((k ≫ p') ≫ x'.fst) ≤ min (rank (Z.e (ι .row))) (rank (Z'.e (ι' .row))) + 10 * γ) :
    Joins (fun X => b.D.length b.t ((reads ι _).obj X)) (fun X => b'.D.length b'.t ((reads ι' _).obj X)) Z Z' p p' γ (huge r * γ) := by
  obtain ⟨V, Θ, add, coker⟩ := (isTest_low test small).exists_heart
  have h : IsHeart T w Θ := ⟨isTest_low test small, small.1, add, coker⟩
  obtain ⟨V₁, J₁, ⟨o⟩⟩ := b.exists_over h
  obtain ⟨V₂, J₂, ⟨o'⟩⟩ := b'.exists_over (h.map J₁)
  have c0 := C_pos (r := r); have one := (β.far.window R).one_le
  have ten : 10 * γ ≤ 3 * (numbers r).C ^ 3 * (10 * γ) := le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ (n := 3) one])
  have l : γ ≤ _ := le_trans (by linarith only [pos]) ten
  obtain ⟨⟨E, ρ, a⟩, E', ρ', a'⟩ := And.intro (x.exists_end small.1) (x'.exists_end small.1)
  have two : 10 * γ ≤ 2 * (3 * (numbers r).C ^ 3 * (10 * γ)) := by linarith only [ten, pos]
  have roof : IsRoof E E' p p' := ⟨left.trans l, right.trans l, W, k, by linarith only [large, ten], ((ApproximatingChartedClass.Good.width_le a a' (k ≫ p) (k ≫ p')).trans wide).trans (add_le_add le_rfl ten)⟩
  obtain ⟨W, q, q', l₁, l₂, l₃⟩ := exists_ends ((h.map J₁).map J₂) (o.map J₂) o' E E' (by positivity) roof
  have big : 4320 * graphActionConstant r * (numbers r).C ^ 3 ≤ huge r := by
    grw [← le_huge (n := 6), graphActionConstant]; linarith only [mul_le_mul_of_nonneg_right (numbers r).big.1 (pow_pos c0 5).le, pow_pos c0 5]
  have t0 : 0 ≤ graphActionConstant r := sq_nonneg _
  have u := mul_le_mul_of_nonneg_right big pos.le; have v : 0 ≤ graphActionConstant r * (numbers r).C ^ 3 * γ := by positivity
  refine ⟨V₂, _, _, (o.map J₂).reads ι, o'.reads ι', W, q, q', l₁.trans (by linarith only [u, v]), l₂.trans (by linarith only [u, v]), fun f g f' g' i i' k => ?_⟩
  exact (l₃ ((reads ι _).map f) ((reads ι _).map g) ((reads ι' _).map f') ((reads ι' _).map g') (i.trans l) (i'.trans l) (ApproximatingChartedClass.Good.graph_le a two f g)
    (ApproximatingChartedClass.Good.graph_le a' two f' g') (k.mono l)).mono (by linarith only [u])

end FormsAsCovers.Summit.Far.Lift.Wider.Bridge
