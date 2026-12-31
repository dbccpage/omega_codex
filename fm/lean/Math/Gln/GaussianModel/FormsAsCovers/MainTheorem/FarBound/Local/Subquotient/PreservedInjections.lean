import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Hull

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks Real
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Lift (Support numbers reach Rep)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {F Q X Y W : 𝔸.Mod R} {P : GrMod 𝒜 (Spaces R)} {V : Spaces R} {c : G} {e L : ℝ}

theorem neg_cone (f : X ⟶ Y) (c) :
    side (.Iio 0) (cone f) c ≤ side (.Iio 0) Y c + side (.Iio 0) X c + (len ((coh 0 X).obj c) - rank ((cohMap f).app c)) := by
  refine hasSum_le (fun j => ?_) (hasSum_side ..) (((hasSum_side ..).add ((Equiv.addRight 1).hasSum_iff.2 (hasSum_side ..))).add (hasSum_ite_eq (-1) _))
  have := Language.Thick.homologyLength_cone_eq_sub_hrank f c j
  simp only [← len_coh] at this
  have x := (hrank f.hom c j).toReal_nonneg; have y := (hrank f.hom c (j + 1)).toReal_nonneg
  obtain l | rfl | l := lt_trichotomy j (-1)
  · simp [l.ne, show j < 0 by omega, show j + 1 < 0 by omega]; linarith
  · rw [neg_add_cancel, hrank_eq, ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _)] at this; simp; linarith
  · simp [l.ne', show 0 ≤ j by omega, show 0 ≤ j + 1 by omega]

variable [Module ℝ G] [Algebra ℚ R] [NeZero r] {A : Rich 𝔸} {D : Support A} {t : 𝔸.Mod R → ℝ}
local notation "𝐚" => (r + 1) • D.h
local notation "𝐛" => Lift.Numbers.b (numbers r) • D.h
local notation "𝐍" => Lift.Numbers.N (numbers r)
local notation "𝐂" => Lift.Numbers.C (numbers r)

variable (D) in
def Stable (v : V ⟶ (coh 0 Y).obj c) : Prop := ∀ f : Lift.Frac A, f.1 ∈ D.charts → ∀ ⦃U⦄ (p : _ ⟶ U), v ≫ p = 0 → v ≫ (cohMap (Lift.frac f Y)).app c ≫ p = 0

theorem frac_natural (x : D.Has X) (y : D.Has Y) (p : X ⟶ Y) {f : Lift.Frac A} (m : f.1 ∈ D.charts) (c) :
    (cohMap p).app c ≫ (cohMap (Lift.frac f Y)).app c = (cohMap (Lift.frac f X)).app c ≫ (cohMap p).app c := by
  simp only [← GrMod.comp_app, ← cohMap_comp, x.inv.natural y.inv p m]

theorem isIso_lo (Y : 𝔸.Mod R) {n} (l : n ≤ (numbers r).b) : IsIso ((cohMap ((D.σ R).loι (1 / 5) Y)).app (n • D.h)) :=
  have row := (D.window R).isRow (nef_sub D.ample.nef l); have k := (D.σ R).isCut (1 / 5) Y
  @isIso_of_mono_of_epi _ _ _ _ _ _ (row.mono k.tri k.above.mono) (row.epi k.tri k.above)

theorem has_lo (y : D.Has Y) (a : (D.σ R).above (-(1 / 5)) Y) : (D.cls R).Has ((D.σ R).lo (1 / 5) Y) ∧ (D.σ R).above (-(1 / 5)) ((D.σ R).lo (1 / 5) Y) :=
  have k := (D.σ R).cuts (1 / 5) Y; have up : (D.σ R).above (-(1 / 5)) _ := k.isExt.above₁ a k.above
  ⟨⟨⟨up.mono, k.below⟩, (Lift.Class.mem_cut (s := D.cls R) _ y).1⟩, up⟩

theorem exists_clean_quot (y : (D.cls R).Has Y) {v : V ⟶ (coh 0 Y).obj 𝐛} (st : Stable D v) : ∃ (X : _) (q : Y ⟶ X), (D.cls R).Has X ∧ (D.σ R).above (-(1 / 5)) X ∧
    v ≫ (cohMap q).app _ = 0 ∧ ∀ ⦃W⦄ (p : Y ⟶ W), (D.σ R).above (-(1 / 5)) W → v ≫ (cohMap p).app _ = 0 → ∃ m, q ≫ m = p := by
  have w := D.window R
  obtain ⟨T, s⟩ := (w.isRow (nef_sub D.ample.nef le_rfl)).exists_span w.complete y.band v
  have z := (y.gap T.tri.isExt (Support.loose_sub T.tri.isExt y.2 (Support.inv_sub (fun c m => Support.turns (.inl ⟨c, m, rfl⟩)) T.tri y.2.inv T.below T.above fun f m =>
    s T.above _ (by simpa [show T.w ≫ (cohMap T.i).app _ ≫ _ = _ from (reassoc_of% T.fac) _] using st f m _ T.kill)) T.below T.above) T.below T.above).2
  have k := (D.σ R).isCut (-(1 / 5)) T.Z
  refine ⟨_, T.q ≫ (D.σ R).hiπ _ _, ⟨⟨k.above.mono, k.tri.isExt.below₃ k.below z.1.2⟩, (Lift.Class.mem_cut _ z.2).2⟩, k.above,
    by rw [cohMap_comp]; exact ((reassoc_of% T.kill) _).trans zero_comp, fun W p up kill => ?_⟩
  obtain ⟨m, rfl⟩ := T.tri.desc p (s up.mono _ (by rw [Functor.map_comp, reassoc_of% T.fac]; exact kill))
  obtain ⟨m, rfl⟩ := k.tri.desc m ((D.σ R).below_iff.1 k.below _ up _)
  exact ⟨m, Category.assoc ..⟩

theorem ν_le_of (h : D.IsTest t) (x : (D.cls R).Has X) (y : (D.cls R).Has Y) (up : (D.σ R).above (-(1 / 5)) Y) (s : X ⟶ Y) (m : Y ⟶ W)
    (clean : ∀ n ≤ 𝐍, ∀ j < 0, W.obj.hl (n • D.h) j = 0)
    (inj : ∀ n ∈ Icc 1 𝐍, irreg X (n • D.h) + (len ((coh 0 X).obj (n • D.h)) - rank ((cohMap (s ≫ m)).app (n • D.h))) ≤ e) :
    (D.cls R).ν t X ≤ (D.cls R).ν t Y + 8000 * (𝐂 * e) := by
  have w := D.window R
  have low := w.lo_le (X := cone (s ≫ m)) (η := e) fun n l => by grw [neg_cone, side_eq_zero (J := .Iio 0) (clean n (mem_Icc.1 l).2), neg_le_irreg, zero_add, inj n l]
  obtain ⟨_, k⟩ := (tri_cone m).inv
  obtain ⟨_, _, o⟩ := ext_comp (f := s) (g := m) rfl
  have le := lo_ext (σ := D.σ R) o.inv.choose_spec.isExt (-(1 / 5)) (0 - 7 / 5)
  have above : (D.σ R).above (-(1 / 5)) W := w.above_of fun n l => clean n (mem_Icc.1 l).2
  grw [(D.σ R).mass_lo_eq_zero.2 (k.isExt.above₁ up above), low] at le
  have mid := mass_le_mid (D.σ R) 0 (cone s)
  rw [(D.σ R).mass_hi_eq_zero.2 ((ext_cone s).below₃ x.1.2 y.1.2.mono : (D.σ R).below (0 + 7 / 5) _)] at mid
  unfold Lift.Class.ν
  linarith [(abs_le.1 (h.cls.test_cone s x y)).1, (D.σ R).proj_additive 0 (ext_cone s), (D.σ R).mass_nonneg (cone s), (D.σ R).mass_nonneg ((D.σ R).lo (0 - 7 / 5) (cone s))]

theorem exists_roof_mass_cone_le (q : (D.cls R).Has Q) (y : (D.cls R).Has Y) (a : (D.σ R).above (-(1 / 5)) Q) (b : (D.σ R).above (-(1 / 5)) Y)
    (reg : ∀ n ∈ Icc 1 𝐍, irreg Q (n • D.h) ≤ e) {Z : Rep (Spaces R) (Lift.Arrows D.charts)} (u : Z ⟶ parallelFamily (D.act Q)) (v : Z ⟶ parallelFamily (D.act Y))
    (onto : len ((coh 0 Q).obj 𝐚) ≤ rank (u.app .zero) + e) (map : beyond (u.app .one) (v.app .one) ≤ e) :
    ∃ (X : _) (i : X ⟶ Q) (j : X ⟶ Y) (w : _), (D.cls R).Has X ∧ (D.cls R).Spans (D.rule R).A w ∧ w ≫ (cohMap i).app 𝐚 = u.app .zero ∧ w ≫ (cohMap j).app 𝐚 = v.app .zero ∧
      (D.σ R).mass (cone i) ≤ 1000 * (𝐂 * (𝐂 * e)) := by
  obtain ⟨T, w, spans, first, second, width⟩ := Lift.Scene.exists_graph (s := (D.rule R).toScene) (u.app .zero) (v.app .zero) q y
  refine ⟨_, _, _, w, T.sub, spans, first, second, ?_⟩
  obtain ⟨O, j, low, le⟩ := Support.key T.sub spans (T.i ≫ biprod.fst) a.mono reg
  have short : reach (w ≫ D.act T.N ·) ≤ len ((coh 0 Q).obj 𝐛) + e := by
    refine width.trans_le ((Lift.reach_le (biprod.lift (u.app .one) (v.app .one)) fun i => ⟨Lift.arrow Z i, by apply biprod.hom_ext <;> simp [Lift.arrow_comm]⟩).trans ?_)
    have := rank_comp_eq (biprod.lift (u.app .one) (v.app .one)) biprod.fst
    rw [biprod.lift_fst, show kernel.ι (u.app .one) ≫ biprod.lift _ _ = (kernel.ι _ ≫ v.app .one) ≫ biprod.inr by apply biprod.hom_ext <;> simp, rank_comp_mono] at this
    unfold beyond at map; linarith [show _ ≤ len ((coh 0 Q).obj 𝐛) from rank_le_tgt (u.app .one)]
  have up : (D.σ R).above (-(1 / 5)) T.N := T.tri.isExt.above₁ (Slicing.Between.biprod (σ := (D.σ R).toSlicing) ⟨a, q.1.2⟩ ⟨b, y.1.2⟩).1 T.has.1.1 (by linarith [pi_gt_three])
  have above : (D.σ R).above (-(1 / 5) - π) _ := (ext_cone (T.i ≫ biprod.fst)).above₃ up a.mono
  have gap := Frame.mass_sub_le (σ := D.σ R) (ext_comp (f := j) rfl) (low.mono (by linarith [pi_lt_d2])) above
  have pos : 0 ≤ e := (RamanujanBound.rank_nonneg _).trans map
  have C1 := (D.window R).one_le
  rw [show w ≫ (cohMap (T.i ≫ biprod.fst)).app _ = u.app .zero from first] at le
  grw [short, onto] at le
  grw [(D.σ R).isNorm.le₃ (ext_comp (f := j) (g := T.i ≫ biprod.fst) rfl), gap, le]
  linarith [le_mul_of_one_le_left (show 0 ≤ 𝐂 * e by positivity) C1, show 0 ≤ 𝐂 * e by positivity]

end FormsAsCovers.Summit.Far.Subquotient₃
