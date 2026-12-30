import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.CuttingAndGluing
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickAlongDivisor.ThickPart

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Language.True Transport Filter Topology Scales
open FormsAsCovers.Shear (tw sec)
open FormsAsCovers.Tests (Cox Filtration)
open Grand.Limit (Divisors)

section
variable {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] (K : Cox 𝔸 P) {γ : G} (pos : 0 ≤ K.ord γ)

theorem act_eqToHom (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b'} (e : a = a') (e' : b = b') (x) :
    M.act a b x ≫ eqToHom (congrArg M.obj e') = eqToHom (congrArg M.obj e) ≫ M.act a' b' x := by subst e e'; simp

variable (R) in
def shiftTwistIso (g : G) : GrMod.twistF 𝒜 _ g ⋙ twistSequenceFunctor R K pos ≅ twistSequenceFunctor R K pos ⋙ GrMod.twistF 𝒜 _ g :=
  NatIso.ofComponents (fun M => GrMod.isoMk (fun a => NatIso.ofComponents (fun n => eqToIso (congrArg M.obj (add_right_comm a (lag n • γ) g)))
    fun _ => act_eqToHom M (add_right_comm ..) (add_right_comm ..) _) <| by
      intros; exact NatTrans.ext (funext fun _ => act_eqToHom M (add_right_comm ..) (add_right_comm ..) _))
    fun f => GrMod.hom_ext fun _ => NatTrans.ext (funext fun _ => eqToHom_naturality f.app (add_right_comm ..))

variable [NeZero r] [Algebra ℚ R]

theorem sec_along (y g) (E : 𝔸.Mod R) : ∃ e : _ ≅ _, (along R K pos).map (sec y g E) ≫ e.hom = sec y g ((along R K pos).obj E) := by
  let m := model 𝔸 𝔸 (almost R K pos)
  have times {X : 𝔸.Large R} {L} (i : X ≅ (𝔸.Q R).obj L) := Model.id_on i ▸ Model.id.strict (.twist g) ((toTwistF _ _ y g).mapHomologicalComplex _) i
  let i := NatIso.mapHomologicalComplex (F := GrMod.twistF 𝒜 _ g ⋙ almost R K pos) (G := almost R K pos ⋙ GrMod.twistF 𝒜 _ g)
    (Functor.isoWhiskerRight (shiftTwistIso R K pos g) (@GrMod.mapCoefficientsFunctor _ _ _ _ _ _ _ _ _ _ _ _ _ colim ⟨colimit.hom_ext fun j => by simp [colim]⟩)) (.up ℤ)
  have swap := ((Model.twist g).comp m).strict (m.comp (.twist g)) i.hom E.obj.complexIso
  rw [Model.comp_on, Model.comp_on] at swap
  refine ⟨ObjectProperty.isoMk _ ((((Model.twist g).comp m).liftIso (m.comp (.twist g)) i).app E.obj), ObjectProperty.hom_ext _ <|
    (((times E.obj.complexIso).map m).comp swap).ext (times _) fun n a => (colim.map_comp ..).symm.trans (into_ext K pos _ fun k => ?_)⟩
  exact (ι_colimMap ..).trans (((act_eqToHom (E.obj.cx.X n) rfl (add_right_comm ..) y.1).trans (Category.id_comp _) =≫ _).trans (into_act ..).symm)

theorem size_along {A : Rich 𝔸} {h} (ample : IsAmple A h) (E : 𝔸.Mod R) : size h ((along R K pos).obj E) ≤ cost r 1 * size h E := by
  obtain ⟨u, mono, eq, le, -⟩ := exists_ranks K pos E.obj
  have sum (X : 𝔸.Mod R) : .ofReal (size h X) = tot ample.axes X.obj.hl 0 := by
    rw [size_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => Tests.Mods.row_nonneg ..]; simp only [tot, ofReal_row, add_zero]; rfl
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cost_twist_constant_pos ..).le (size_nonneg ..)), sum, show ((along R K pos).obj E).obj.hl = _ from funext₂ eq, tot_iSup mono]
  refine iSup_le fun n => ?_
  obtain ⟨c, d⟩ := exists_dom ample γ
  obtain ⟨m, l, small⟩ := ((eventually_ge_atTop n).and (((tendsto_neg_lag_nhdsGT_zero.mono_right nhdsWithin_le_nhds).mul_const c).eventually_le_const (u := 1) (by simp))).exists
  grw [← size_tw ample.nef ((d.neg.smul (neg_nonneg.2 (lag_lt_zero m).le)).congr (b := lag m • γ) |>.of_le ample.nef small), sum]
  exact tot_le fun c j => (mono l _ j).trans ((le ..).2.trans (cohomologyLength_twist₂ ..).ge)

end

variable {P A R : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] {F : Filtration (convex P) d A} [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex}
  {o C : P → ℝ} {t : (F.axes H).Mod R → ℝ} {E : (F.axes H).Mod R} {a ε : ℝ}

abbrev partAlongDirection (E : (F.axes H).Mod R) : (F.axes H).Mod R := (along R (F.cox H) (γ := Exact.direction H) Exact.direction_nonneg).obj E

theorem ripe_iso_of_isThickOnMajorant (m : IsThickOnMajorant E) : Nonempty (partAlongDirection E ≅ E) := along_iso _ _ m

theorem lies_ripe_of_lies (l : Lies C E) : Lies C (partAlongDirection E) := l.imp fun _ k => (Cox.killed_ob_iff ..).2 <| ((Cox.killed_ob_iff ..).1 k).imp fun g ⟨p, q, z⟩ => by
  obtain ⟨e, k⟩ := sec_along (F.cox H) (γ := Exact.direction H) Exact.direction_nonneg ((F.cox H).form g).cen ((F.cox H).form g).g E
  rw [(Category.id_comp _).symm.trans ((kills_iff (f := 𝟙 E)).1 z)] at k
  exact ⟨p, q, (kills_iff (f := 𝟙 (partAlongDirection E))).2 (by simp [← k])⟩

theorem sits_ripe_of_off_of_lies (off : Off o E) (l : Lies C E) : Sits o C (partAlongDirection E) := by
  refine ⟨thick_along .., ?_, lies_ripe_of_lies l⟩
  unfold Off at *; generalize (F.cox H).form _ = y at *
  obtain ⟨e, k⟩ := sec_along (F.cox H) (γ := Exact.direction H) Exact.direction_nonneg y.cen y.g E
  have : IsIso (sec y.cen y.g E) := @isIso_of_reflects_iso _ _ _ _ _ _ _ (isFin _).ι off _
  have : IsIso (sec y.cen y.g (partAlongDirection E)) := k ▸ inferInstance
  exact (isFin _).ι.map_isIso (sec y.cen y.g (partAlongDirection E))

theorem abs_test_ripe_le_size {h} (ample : IsAmple (F.rich H) h) (pos : 0 ≤ a) (le : ∀ E, Sits o C E → |t E| ≤ a * size h E) (off : Off o E) (l : Lies C E) :
    |t (partAlongDirection E)| ≤ a * cost d 1 * size h E := by grw [le _ (sits_ripe_of_off_of_lies off l), size_along _ _ ample, mul_assoc]

theorem Support.isTest_mul_ripe (D : Support (F.rich H)) (sits : ∀ ⦃E : (F.axes H).Mod R⦄, D.Has E → Off o E ∧ Lies C E) (add : AddsOn o C t) (pos : 0 ≤ a)
    (le : ∀ E, Sits o C E → |t E| ≤ a * size D.h E) (tiny : huge d * |ε| * (a * cost d 1) ≤ 1) : D.IsTest fun E => ε * t (partAlongDirection E) := by
  have s {E} (e : D.Has E) := sits_ripe_of_off_of_lies (sits e).1 (sits e).2
  refine ⟨fun _ _ _ e x y z => by rw [← mul_add, ← add (e.map (along ..)) (s x) (s y) (s z)], fun E e => ?_⟩
  have := huge_pos (r := d)
  grw [abs_mul, abs_test_ripe_le_size D.ample pos le (sits e).1 (sits e).2]
  linarith [mul_le_of_le_one_left (size_nonneg D.h E) tiny]

end FormsAsCovers.Summit.Far.Lift
