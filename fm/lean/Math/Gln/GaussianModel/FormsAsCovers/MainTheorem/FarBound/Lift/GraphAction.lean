import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LocalGlobalComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak
import Mathlib.CategoryTheory.Linear.FunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F Y : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w e γ : ℝ}
  {V V' : Big.{1}} {Θ : (β.far.cls R).prop.FullSubcategory ⥤ V.V} {X X' : Ops (Sym A) (Spaces R)}

variable (r) in
def graphActionConstant : ℝ := (10 ^ 9 * (numbers r).C) ^ 2

theorem le_rule_const_mul (D : Support A) (pos : 0 ≤ e) : e ≤ (D.rule R).K * e ∧ (D.rule R).K * e ≤ graphActionConstant r * e ∧ (D.rule R).K ^ 2 * e = graphActionConstant r * e :=
  have one : 1 ≤ 10 ^ 9 * (numbers r).C := by linarith [(numbers r).big.1]
  ⟨le_mul_of_one_le_left pos one, mul_le_mul_of_nonneg_right (le_self_pow₀ one two_ne_zero) pos, rfl⟩

variable (T w Θ) in
structure IsHeart : Prop where
  test : (β.far.cls R).IsTest (β.low T w)
  pos : 0 ≤ w
  additive : Θ.Additive
  coker {Y Z : (β.far.cls R).prop.FullSubcategory} (f : Y ⟶ Z) : len (cokernel (Θ.map f)) = (β.far.cls R).corank (β.low T w) f.hom

namespace IsHeart
variable (h : IsHeart T w Θ)
include h

theorem map (J : LenFunctor ℚ V.V V'.V 1) : IsHeart T w (Θ ⋙ J.toFunctor) :=
  have := h.3
  ⟨h.1, h.2, inferInstance, fun f => by simp [← h.coker, len_cokernel, len_obj J.toFunctor, rank_map J.toFunctor]⟩

theorem len_eq (Y) : len (Θ.obj Y) = (β.far.cls R).corank (β.low T w) (0 : Y.1 ⟶ Y.1) := by have := h.3; simpa [len_cokernel] using h.coker (0 : Y ⟶ Y)

theorem le_len (Y) : (β.far.cls R).ν (β.low T w) Y.1 ≤ len (Θ.obj Y) := h.len_eq Y ▸ h.1.le_corank_of Y.2 Y.2 Y.2 (𝟙 _) zero_comp (by simp)

end IsHeart

namespace ApproximatingLocalClass
variable (b : β.ApproximatingLocalClass T w)

variable (Θ) in
structure Over where
  H : Rep (Spaces R) (Arrows b.D.charts) ⥤ V.V
  lifts : Lifts H ((b.D.rule R).size b.t)
  τ (F : b.Both.FullSubcategory) : H.obj (b.rows.obj F) ⟶ Θ.obj (b.toFar.obj F)
  natural {O F : b.Both.FullSubcategory} (p : O ⟶ F) : τ O ≫ Θ.map (b.toFar.map p) = H.map (b.rows.map p) ≫ τ F
  epi (F : b.Both.FullSubcategory) : (b.D.cls R).Spans (b.D.rule R).A (Y := F.1) (𝟙 _) → Epi (τ F)

variable (X e) in
structure End where
  F : b.Both.FullSubcategory
  near : b.J.Near X.e F.1 e
  narrow : (b.D.σ R).Between (-(1 / 5)) (1 / 5) F.1
  close : (b.D.cls R).ν b.t F.1 - (β.far.cls R).ν (β.low T w) F.1 ≤ graphActionConstant r * e

theorem exists_over (h : IsHeart T w Θ) : ∃ (V' : Big.{1}) (J : LenFunctor ℚ V.V V'.V 1), Nonempty (b.Over (Θ ⋙ J.toFunctor)) := by
  obtain ⟨W, H, l⟩ := (Rule.isSylvester (s := b.D.rule R) b.test.cls).exists_lift
  have := h.3; have := l.1
  obtain ⟨g, generic⟩ := Hall.exists_generic ℚ (b.rows ⋙ H) (b.toFar ⋙ Θ)
  refine ⟨.of g.D, g.J', ⟨_, l.map g.J, g.app, fun p => (g.naturality p).symm, fun F spans => generic.epi fun x y => ?_⟩⟩
  have k := formula_le h.1 h.2 spans (biprod.lift x y) biprod.inl_snd biprod.inr_snd biprod.total
  rw [biprod.lift_snd] at k
  rw [len_formula, len_formula]
  exact (congrArg₂ _ (h.coker (b.toFar.map _)) (h.coker (b.toFar.map _))).trans_le (k.trans (congrArg₂ _ (l.coker _) (l.coker _)).ge)

variable {b}

def Over.map (o : b.Over Θ) (J : LenFunctor ℚ V.V V'.V 1) : b.Over (Θ ⋙ J.toFunctor) :=
  ⟨_, o.lifts.map J, fun F => J.map (o.τ F), fun p => (J.map_comp ..).symm.trans ((J.congr_map (o.natural p)).trans (J.map_comp ..)),
    fun F k => have := o.epi F k; J.toFunctor.map_epi (o.τ F)⟩

theorem Over.coker_le (o : b.Over Θ) {P Q} (f : P ⟶ Q) : len (cokernel (o.H.map f)) ≤ (b.D.rule R).K * (len (tgt Q) - rank (f.app .one)) := by
  rw [o.lifts.coker, ← len_coker]; exact Rule.size_le_len (s := b.D.rule R) b.test.cls _

theorem Holds.nonempty (h : b.Holds X.e γ) (pos : 0 ≤ w) : Nonempty (b.End (3 * (numbers r).C ^ 3 * γ) X) := by
  obtain ⟨F, ⟨n⟩, far, small⟩ := h
  obtain ⟨m⟩ := n.trim
  have cut {Y : 𝔸.Mod R} θ (y : b.J.Has Y) (far : β.far.Has Y) : β.far.Has ((b.D.σ R).lo θ Y) ∧ β.far.Has ((b.D.σ R).hi θ Y) :=
    have k := (b.J.cls R).mem_cut θ y
    have t : (β.far.σ R).Cuts θ _ Y _ := ⟨(b.D.σ R).isExt θ Y, (angles (k.1.inv.mono Set.subset_union_right) b.eq _).1.2 ((b.D.σ R).below_lo ..),
      (angles (k.2.inv.mono Set.subset_union_right) b.eq _).2.2 ((b.D.σ R).above_hi ..)⟩
    far.gap t.1 ((β.far.window R).loose_cut (Set.forall_mem_image.2 fun c _ => c.nef) t far.loose).1 t.2 t.3 (by linarith [Real.pi_gt_three])
  have narrow := ((b.D.σ R).above_hi (-(1 / 5)) F).between_lo (1 / 5)
  have both : b.Both _ := ⟨⟨narrow.mono, m.has⟩, (cut _ ((b.J.cls R).mem_cut _ n.has).2 (cut _ n.has far).2).1⟩
  refine ⟨⟨_, both⟩, m, narrow, both.ν_sub.trans_le ?_⟩
  have c0 := C_pos (r := r); have k := b.D.window R; have := n.nonneg
  grw [le_of_abs_le (b.close both.near.2 both.inv both.2), k.le_mass, le_of_abs_le (b.D.abs_lean_le _), (b.D.σ R).mass_lo_le, (b.D.σ R).mass_hi_le, k.mass_le, graphActionConstant]
  linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (numbers r).C), show 0 ≤ (numbers r).C ^ 2 * γ by positivity,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k.one_le (show 2 ≤ 5 by omega)) this]

namespace End
variable (E : b.End e X)

abbrev fst := E.near.fst ≫ β.cross b.D.h (r + 1) E.F.1
abbrev snd := E.near.snd ≫ β.cross b.D.h (numbers r).b E.F.1

abbrev comap (x : X' ⟶ X) (l : isoError x.f ≤ e) : b.End (2 * e) X' := by
  have e0 := E.near.nonneg; have : 0 ≤ graphActionConstant r := sq_nonneg _
  have l := (isoError_eq _).ge.trans l
  have onto {Z} {f : X.obj ⟶ Z} (k : len (cokernel f) ≤ e) : len (cokernel (x.f ≫ f)) ≤ 2 * e := by
    rw [len_cokernel] at k ⊢; linarith only [k, l, rank_sylvester x.f f, rank_le_src x.f]
  refine ⟨E.F, ⟨x.f ≫ E.near.fst, x.f ≫ E.near.snd, E.near.has, fun n m => (E.near.reg n m).trans (by linarith), by rw [x.comm_assoc, E.near.row],
    fun _ => by rw [x.comm_assoc, E.near.sec, Category.assoc], fun f m => by simp only [Category.assoc, x.comm_assoc, E.near.frac f m], E.near.onto.imp onto onto, ?_⟩,
    E.narrow, E.close.trans (by gcongr; linarith)⟩
  have a := rank_frobenius x.f (X.e .row) E.near.snd
  rw [E.near.row, ← x.comm] at a
  linarith only [a, l, E.near.inj, rank_sylvester (X'.e .row) x.f, rank_le_tgt x.f]

theorem regular : (b.J.rule R).Regular E.F.1 e := Support.regular E.near.has E.narrow E.near.reg

variable (b) in
theorem joint_test : (b.J.cls R).IsTest b.t :=
  have k {Y : 𝔸.Mod R} (y : b.J.Has Y) : b.D.Has Y := ⟨y.1, y.inv.mono Set.subset_union_left, y.3, y.4⟩
  ⟨fun _ _ _ t x y z => b.test.1 t (k x) (k y) (k z), fun _ y => b.test.cls.2 (k y)⟩

variable (h : IsHeart T w Θ)
include h

theorem coker_le {O : b.Both.FullSubcategory} (p : O ⟶ E.F) {v} (fac : v ≫ (cohMap p.hom).app _ = E.near.fst) :
    len (cokernel (Θ.map (b.toFar.map p))) ≤ 2 * graphActionConstant r * e := by
  obtain ⟨Q, z, le⟩ := E.F.2.exists_far h.1 O.2 p.hom
  have q := E.regular.quot_le (joint_test b) Q (v := E.near.fst) (by simp [← fac, ← GrMod.comp_app, ← cohMap_comp, z])
  have := (b.J.rule R).pos
  grw [show len ((b.J.rule R).A.obj _) ≤ _ from E.near.fst_le] at q
  exact (h.coker _).trans_le (le.trans (((E.F.2.quot Q).2.ν_le h.2).trans (q.trans (by linarith only [(le_rule_const_mul (R := R) b.J E.near.nonneg).2.1]))))

theorem exists_graph (x : X ⟶ X') (ψ : b.J.Near X'.e E.F.1 γ) :
    ∃ (O : b.Both.FullSubcategory) (p q : O ⟶ E.F) (P : _) (i : P ⟶ (pencil b.D.charts).obj X) (j : P ⟶ b.rows.obj O),
    j ≫ b.rows.map p = i ≫ E.near.hom Set.subset_union_left ∧ j ≫ b.rows.map q = i ≫ (pencil _).map x ≫ ψ.hom Set.subset_union_left ∧
    (b.D.rule R).K * (len (tgt ((pencil b.D.charts).obj X)) - rank (i.app .one)) ≤ 4 * graphActionConstant r * e ∧
    len (Θ.obj (b.toFar.obj O)) ≤ rank (Θ.map (b.toFar.map p)) + 7 * graphActionConstant r * e ∧
    ∀ {W U} {v : U ⟶ _} {k : U ⟶ _} (f g : W ⟶ b.toFar.obj E.F), (β.far.cls R).Spans (β.far.rule R).A (Y := W.1) v → v ≫ (cohMap f.hom).app _ = k ≫ E.fst →
      v ≫ (cohMap g.hom).app _ = k ≫ x.f ≫ ψ.fst ≫ β.cross b.D.h (r + 1) _ → ∃ u, u ≫ b.toFar.map p = f ∧ u ≫ b.toFar.map q = g := by
  obtain ⟨Q, v, spans, e₁, e₂, -⟩ := Scene.exists_graph (s := (b.J.rule R).toScene) E.near.fst (x.f ≫ ψ.fst) E.F.2.1 E.F.2.1
  obtain ⟨n, m⟩ := (E.F.2.sum E.F.2).quot Q
  obtain ⟨φ, φ₁, φ₂, fac⟩ : ∃ φ : (pencil b.J.charts).obj X ⟶ parallelFamily (b.J.act (E.F.1 ⊞ E.F.1)),
      φ.app .one ≫ (cohMap biprod.fst).app _ = (E.near.hom le_rfl).app .one ∧
      φ.app .one ≫ (cohMap biprod.snd).app _ = (second A _).map x ≫ (ψ.hom le_rfl).app .one ∧ φ.app .zero = v ≫ (cohMap Q.i).app _ := by
    refine ⟨E.near.hom le_rfl ≫ Support.rowsMap E.near.has (E.F.2.sum E.F.2).1.2 biprod.inl +
      (pencil _).map x ≫ ψ.hom le_rfl ≫ Support.rowsMap E.near.has (E.F.2.sum E.F.2).1.2 biprod.inr, ?_, ?_, rows_ext ?_ ?_⟩ <;>
      simp [← GrMod.comp_app, ← cohMap_comp, e₁, e₂]
  have comm i : arrow ((pencil b.J.charts).obj X) i ≫ φ.app .one = (v ≫ b.J.act _ i) ≫ (cohMap Q.i).app _ := by
    rw [arrow_comm, fac, Category.assoc, Category.assoc]; exact _ ≫= (b.J.rule R).natural Q.sub.unit (E.F.2.sum E.F.2).1.unit Q.i i
  have : Mono ((cohMap Q.i).app ((numbers r).b • b.D.h)) := (b.J.rule R).second.mono Q.tri Q.has.1.1.mono
  have width := ((reach_le _ fun i => ⟨_, pullback.lift_snd _ _ (comm i)⟩).trans (rank_le_src _)).trans (rank_of_mono (pullback.fst ..)).ge
  have short := le_of_abs_le ((abs_len_sub_le ((E.near.hom le_rfl).app .one)).trans (E.near.snd_le _))
  have K0 : 0 < (b.J.rule R).K := mul_pos (by norm_num) C_pos
  obtain ⟨t₁, t₂, t₃⟩ := le_rule_const_mul (R := R) b.J E.near.nonneg
  have gap : len ((b.J.rule R).A.obj E.F.1) - rank (v ≫ (b.J.rule R).A.map (Q.i ≫ biprod.fst)) + e ≤ 2 * e := by rw [e₁]; linarith only [E.near.fst_le]
  refine ⟨⟨_, n⟩, ObjectProperty.homMk (Q.i ≫ biprod.fst), ObjectProperty.homMk (Q.i ≫ biprod.snd),
    parallelFamily fun i => pullback.lift _ _ (comm ⟨i.1, fun f m => .inl (i.2 f m)⟩),
    homMk (𝟙 _) (pullback.fst ..) fun _ => (pullback.lift_fst ..).trans (Category.id_comp _).symm, homMk v (pullback.snd ..) fun _ => pullback.lift_snd ..,
    ?_, ?_, ?_, ?_, fun {W U u k} f g spans h₁ h₂ => ?_⟩
  · ext (_ | _) : 2
    exacts [e₁.trans (Category.id_comp _).symm, by simpa [← pullback.condition_assoc] using pullback.fst (φ.app .one) ((cohMap Q.i).app _) ≫= φ₁]
  · ext (_ | _) : 2
    exacts [e₂.trans (Category.id_comp _).symm, by simpa [← pullback.condition_assoc] using pullback.fst (φ.app .one) ((cohMap Q.i).app _) ≫= φ₂]
  · have l := E.regular.le_reach K0 (Q.i ≫ biprod.fst) Q.sub spans
    grw [gap] at l
    exact (mul_le_mul_of_nonneg_left (show _ ≤ 2 * e + (b.J.rule R).K * (2 * e) by dsimp at l width short ⊢; linarith only [l, width, short]) K0.le).trans
      (by linarith only [t₂, t₃])
  · obtain ⟨S, -, le⟩ := n.exists_far h.1 n (0 : Q.N ⟶ _)
    have l := ((h.len_eq ⟨_, n.far⟩).trans_le le).trans (((n.quot S).2.ν_le h.2).trans (E.regular.ν_quot_le (joint_test b) (Q.i ≫ biprod.fst) Q.sub spans S))
    grw [gap, show reach (v ≫ (b.J.rule R).act Q.N ·) - len ((b.J.rule R).B.obj E.F.1) ≤ 2 * e from (sub_le_sub_right (width.trans (rank_le_tgt _)) _).trans short] at l
    have c := E.coker_le h (O := ⟨_, n⟩) (ObjectProperty.homMk (Q.i ≫ biprod.fst)) e₁
    rw [len_cokernel] at c
    linarith only [show len (Θ.obj (b.toFar.obj ⟨_, n⟩)) ≤ (b.D.cls R).ν b.t E.F.1 + _ + _ from l, c, E.close,
      show (β.far.cls R).ν _ E.F.1 ≤ _ from h.le_len (b.toFar.obj E.F), t₂, t₃]
  obtain ⟨y, eq⟩ := Q.tri.lift (biprod.lift f.hom g.hom) <| spans m.far.unit m.far.1.1 _ <| by
    have eq : u ≫ (cohMap (biprod.lift f.hom g.hom)).app _ = k ≫ v ≫ β.cross b.D.h (r + 1) _ ≫ (cohMap Q.i).app _ := by
      simp only [cohMap_comp, GrMod.comp_app] at e₁ e₂
      apply rows_ext <;> simp [← GrMod.comp_app, ← cohMap_comp, cross_comm, reassoc_of% e₁, reassoc_of% e₂, h₁, h₂]
    rw [Functor.map_comp]; exact ((reassoc_of% eq) _).trans (by simp [app_comp_app Q.tri])
  exact ⟨ObjectProperty.homMk y, ObjectProperty.hom_ext _ (((reassoc_of% eq) _).trans (biprod.lift_fst ..)),
    ObjectProperty.hom_ext _ (((reassoc_of% eq) _).trans (biprod.lift_snd ..))⟩

theorem exists_map (o : b.Over Θ) : ∃ α : o.H.obj ((pencil _).obj X) ⟶ Θ.obj (b.toFar.obj E.F), isoError α ≤ 15 * graphActionConstant r * e ∧
    ∀ {X'} (x y : X' ⟶ X) {W U} {v : U ⟶ _} (k : U ⟶ _) (f g : W ⟶ b.toFar.obj E.F), isoError x.f ≤ e → (β.far.cls R).Spans (β.far.rule R).A (Y := W.1) v →
      v ≫ (cohMap f.hom).app _ = k ≫ x.f ≫ E.fst → v ≫ (cohMap g.hom).app _ = k ≫ y.f ≫ E.fst →
        Carries α (o.H.map ((pencil _).map x)) (o.H.map ((pencil _).map y)) (Θ.map f) (Θ.map g) (38 * graphActionConstant r * e) := by
  have e0 := E.near.nonneg; have := (b.D.rule R).pos
  obtain ⟨t₁, t₂, t₃⟩ := le_rule_const_mul (R := R) b.D e0
  let φ : (pencil b.D.charts).obj X ⟶ b.rows.obj E.F := E.near.hom Set.subset_union_left
  refine ⟨o.H.map φ ≫ o.τ E.F, (and_iff_left_of_imp fun err X' x y W U v k f g l spans h₁ h₂ => ?_).2 ?_⟩
  swap
  · have near : (b.D.rule R).Near φ (2 * e) := ⟨Support.regular E.F.2.near.2 E.narrow fun k l => (E.near.reg k l).trans (by linarith),
      E.near.fst_le.trans (add_le_add le_rfl (by linarith)), E.near.snd_le _⟩
    have up := (o.lifts.len _).trans_le (near.size_le b.test.cls)
    have c₁ := (o.coker_le φ).trans (mul_le_mul_of_nonneg_left (((len_cokernel _).ge.trans (le_add_of_nonneg_left (len_nonneg _))).trans near.snd) this)
    obtain ⟨_, g, m, fac, -, S, strong, t, -⟩ := Support.exists_closure E.F.2.1 E.near.fst
    let O : b.Both.FullSubcategory := ⟨_, (E.F.2.gap S.tri (Support.inv_of t) S.below S.above).1⟩
    have := o.epi O fun _ _ hi p z => strong hi p (by rw [Category.id_comp] at z; exact (_ ≫= z).trans comp_zero)
    have c₂ := E.coker_le h (O := O) (ObjectProperty.homMk S.i) (v := g ≫ S.w) ((Category.assoc ..).trans ((_ ≫= S.fac).trans fac))
    have l := rank_comp_le_right (o.H.map (b.rows.map (X := O) (ObjectProperty.homMk S.i))) (o.τ E.F)
    rw [← o.natural, rank_epi_comp] at l; rw [len_cokernel] at c₁ c₂
    refine (isoError_eq _).trans_le ?_
    linarith only [up, c₁, c₂, l, rank_sylvester (o.H.map φ) (o.τ E.F), E.close, show (β.far.cls R).ν _ E.F.1 ≤ _ from h.le_len (b.toFar.obj E.F), t₂, t₃]
  obtain ⟨O, p, q, P, i, j, e₁, e₂, onto, inj, lift⟩ := (E.comap x l).exists_graph h y E.near
  obtain ⟨u, rfl, rfl⟩ := lift f g spans (h₁.trans (k ≫= (Category.assoc ..).symm)) h₂
  replace e₁ : j ≫ b.rows.map p = i ≫ (pencil _).map x ≫ φ := e₁.trans (i ≫= by ext (_ | _) : 2; exacts [rfl, coequalizer.hom_ext (by simp [φ])])
  rw [Θ.map_comp, Θ.map_comp]
  refine .comp (carries_of (o.H.map j ≫ o.τ O) (o.H.map i) ?_ ?_ ?_) _
  iterate 2 simp only [Category.assoc, o.natural, ← o.H.map_comp_assoc, e₁, e₂, φ]
  have c₁ := o.coker_le i; have c₂ := o.coker_le ((pencil _).map x)
  have s := rank_sylvester x.f (cokernel.π (𝟙 _ - X.e .row))
  rw [show x.f ≫ _ = cokernel.π _ ≫ (second A _).map x from (cokernel.π_desc ..).symm, rank_epi_comp, rank_of_epi (cokernel.π _)] at s
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (show _ ≤ e by dsimp at s ⊢; linarith only [s, l, isoError_eq x.f, rank_le_src x.f]) this)
  rw [len_cokernel] at c₁ c₂ ⊢
  linarith only [c₁, c₂, rank_sylvester (o.H.map i) (o.H.map ((pencil _).map x)), onto, inj, err, t₂]

end End
end ApproximatingLocalClass
end FormsAsCovers.Summit.Far.Lift.Bridge
