import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.PeriodChange

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open scoped Grand.GradedComplexes

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {C : Type*} [Category C] [Abelian C]
  {M N : GrMod 𝒜 C} {a b g : G}

theorem isIso_one (M : GrMod 𝒜 C) (e : a = b) : IsIso (M.act a b 1) := by subst e; rw [M.act_one]; infer_instance

theorem Corner.nonempty_iso (E : Corner M) (E' : Corner N) (φ : M ⟶ N.twist g) (iso : ∀ a, IsIso (φ.app a)) (h : ∀ a, E.e a ≫ φ.app a = φ.app a ≫ E'.e (a + g)) :
    Nonempty (E.mod ≅ E'.mod.twist g) := by
  let F : Corner (N.twist g) := ⟨fun a => E'.e (a + g), fun m => E'.keeps (by rwa [add_sub_add_right_eq_sub])⟩
  let ψ := F.lift (E.incl ≫ φ) fun a => by simp [F, ← h]
  refine ⟨@asIso _ _ _ _ ψ ((GrMod.isIso_iff _).2 fun a => ?_)⟩
  have e : ψ.app a ≫ F.incl.app a = E.incl.app a ≫ φ.app a := F.lift_incl ..
  have := mono_of_mono_fac e
  have := epi_of_epi_fac (f := E.proj a) (g := ψ.app a) (h := φ.app a ≫ F.proj a) (by rw [← cancel_mono (F.incl.app a)]; simpa [e] using h a)
  exact isIso_of_mono_of_epi _

end

section
variable {r N : ℕ} {l : Stage r} {M M' : l.Mod} {Q : l.Cx} {η : ℝ}

theorem IsNearlyRegularModule.of_iso (h : IsNearlyRegularModule l N M η) (i : M ≅ M') : IsNearlyRegularModule l N M' η := by
  have e a b s : M'.act a b s = i.inv.app a ≫ M.act a b s ≫ i.hom.app b := by rw [i.hom.comm, ← GrMod.comp_app_assoc]; simp
  have size c : len (M.obj c) = len (M'.obj c) := len_congr ((GrMod.eval _ _ c).mapIso i)
  refine ⟨fun y m n k => by rw [e, h.kill y m n k]; simp, fun ε p => (h.thick ε p).mono fun _ h s u m c x y => ?_, by simpa only [size] using h.bounded, fun n m => ?_⟩
  · rw [e, rank_epi_comp, rank_comp_mono, ← size]; exact h s u m c x y
  exact (defect_le_add_of_isoError_le (η := 0) i.hom fun _ _ => by rw [isoError_eq_sub, rank_of_mono, size]; linarith).2.trans (by simpa using h.flaw n m)

theorem flaw_eq_of_iso_twist {g} (i : M' ≅ M.twist g) (c) : koszulHomologyLength₃ l.ample.axes M' c = koszulHomologyLength₃ l.ample.axes M (c + g) := (koszulHomologyLength_eq_of_iso i).trans (Robustness.Hodge.koszulHomologyLength_twist (M := M) (g := g))

theorem IsNearlyRegularModule.of_twist {g m} (i : M' ≅ M.twist g) (kill : ∀ y ∈ l.κ.kill, ∀ a c, M.act a c y.x = 0)
    (thick : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ s ∈ l.κ.U, s ∈ l.𝒜 (θ • l.h) → ∀ c ∈ l.window N, c + θ • l.h ∈ l.window N →
      len (M.obj (c + θ • l.h + g)) ≤ rank (M.act (c + g) (c + θ • l.h + g) s) + ε)
    (size : ∀ c ∈ l.window N, len (M.obj (c + g)) ≤ m) (reg : ∀ n ∈ Icc 1 N, Robustness.Ranks.koszulHomologyLength₃ l.ample.axes M' (n • l.h) ≤ η) : IsNearlyRegularModule l N M' η :=
  (IsNearlyRegularModule.mk (M := M.twist g) (fun y m _ _ => kill y m ..) thick ⟨m, size⟩ fun n m => (koszulHomologyLength_eq_of_iso i).symm.trans_le (reg n m)).of_iso i.symm

theorem has_tw (h : l.κ.Has l.h Q) (none : l.κ.unit = ∅) (g) : l.κ.Has l.h ((tw _ _ g).obj Q) := by
  obtain ⟨K, d⟩ := (l.ample.eventually g).exists
  refine ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw l.ample.nef d ..) (by simpa using h.thick.const_mul (cost r K)), fun y m => ?_, by simp [none]⟩
  exact ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans (Tests.Mods.kills_twist_obj.2 ((Category.id_comp _).trans (congrArg (·.hom) (h.kill y m)))))

theorem IsTestValue.twist {a t σ} (h : IsTestValue l N a t σ) (q : l.κ.Has l.h Q) (none : l.κ.unit = ∅) (g) (u : M' ⟶ M) (v : M' ⟶ coh 0 Q) {V} (i : M.twist g ≅ V)
    (k : ∀ n ∈ Icc 1 N, IsIso (u.app (n • l.h + g)) ∧ isoError (v.app (n • l.h + g)) + irreg Q (n • l.h + g) ≤ η) : |σ V - t ((tw _ _ g).obj Q)| ≤ 2 * (a * (N * η)) := by
  obtain ⟨e⟩ : Nonempty (coh 0 ((tw _ _ g).obj Q) ≅ (coh 0 Q).twist g) := Rate.Fast.rows_tw 0 g Q
  refine h.span (has_tw q none g) ((GrMod.twistF _ _ g).map u ≫ i.hom) ((GrMod.twistF _ _ g).map v ≫ e.inv) fun n m =>
    ⟨IsIso.comp_isIso' (k n m).1 ((GrMod.eval _ _ _).mapIso i).isIso_hom, le_of_eq_of_le ?_ (k n m).2⟩
  rw [Frame.irreg_tw, isoError_eq_sub, isoError_eq_sub, GrMod.comp_app, rank_comp_mono, show len ((coh 0 ((tw _ _ g).obj Q)).obj (n • l.h)) = _ from
    len_congr ((GrMod.eval _ _ (n • l.h)).mapIso e)]

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' n b : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {m η : ℝ} {c : ι × Bool → ℝ}

def Lines.Fits.offset (k : f.Fits H H') (c : ι × Bool → ℝ) : Deg H' := ∑ e, c e • k.tip e

@[simp] theorem Lines.Fits.mid_offset (k : f.Fits H H') : k.mid (k.offset c) = 0 := by simp [offset]

theorem Lines.Fits.slope_offset (k : f.Fits H H') : f.slope (k.offset c) = c := by ext; simp [offset, tip, f.slope_pole, Pi.single_apply]

theorem Lines.Fits.dom_offset (k : f.Fits H H') {x : ℝ} (l : ∀ e, |c e| ≤ x) : Dom (X'.self.all.rich H') (x • k.ends) (k.offset c) := by
  have d e : Dom (X'.self.all.rich H') (x • k.tip e) (c e • k.tip e) := .of_abs (f.convex_pole e) (l e)
  rw [ends, offset, smul_sum]
  exact ⟨by rw [← sum_add_distrib]; exact sum_mem fun e _ => (d e).1, by rw [← sum_sub_distrib]; exact sum_mem fun e _ => (d e).2⟩

theorem Shift.nonempty_iso (S : Shift f Y) (k : f.Fits H H') (T c) (W : WideMod Y H R) : Nonempty ((S.cornerAt k T c W).mod ≅ (S.free k T W).twist (k.offset c)) := by
  have e a : k.mid a = k.mid (a + k.offset c) := by simp
  have one a : 1 ∈ Y.wide.deg H (k.mid (a + k.offset c) - k.mid a) := by rw [← e, sub_self]; exact SetLike.one_mem_graded _
  have comm a b x := (W.act_comp' (one b) (k.mid a) x).trans ((congrArg _ (Commute.one_left x).eq).trans (W.act_comp (one a) _ x).symm)
  refine Corner.nonempty_iso _ _ (GrMod.homMk (fun a => W.act (k.mid a) (k.mid (a + k.offset c)) 1) fun a b x m => ?_) (fun a => isIso_one W (e a)) fun a => ?_
  · exact (GrMod.restrict_act _ _ _ W m =≫ _).trans ((comm a b _).trans (_ ≫= (GrMod.restrict_act _ _ (S.toWide k).alg_mem W (by rwa [add_sub_add_right_eq_sub])).symm))
  exact (comm a a _).trans (_ ≫= congrArg (fun s => W.act _ _ (S.only H (cell T s))) (by simp [k.slope_offset]))

namespace Levels
variable (L : Levels f H H') (S : Shift f Y) (z : Sizes d d' (Fintype.card ι))

variable (R) in
def IsSteady (t : (X'.self.all.axes H').Mod R → ℝ) : Prop := ∀ (c) ⦃E⦄, L.Has E → t ((tw _ _ (L.fits.offset c)).obj E) = t E

variable (R) in
structure Holds (n n' : ℕ) (t : (X'.self.all.axes H').Mod R → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  add ⦃E F G⦄ : IsExt E F G → L.Has E → L.Has F → L.Has G → t F = t E + t G
  le ⦃i : ℕ⦄ ⦃E⦄ : i = n ∨ i = n' → L.Has E → |t E| ≤ L.norm B i * size (L.pol i) E
  steady ⦃c : ι × Bool → ℝ⦄ : (∀ e, |c e| ≤ 4 ^ n' / 2) → ∀ ⦃E⦄, L.Has E → |t ((tw _ _ (L.fits.offset c)).obj E) - t E| ≤ L.norm B n' * (1 / 2 ^ n) * size (L.pol n') E
  blind ⦃E⦄ : L.Has E → Grand.GradedComplexes.Kills ((X'.self.all.cox H').form ((4 ^ n' : ℝ) • L.fits.ends)) (𝟙 E.obj) → |t E| ≤ L.norm B n' * (1 / 2 ^ n) * size (L.pol n') E

variable {L z} in
theorem Holds.exists_isTestExtension_of_admissible {t B n' i} (h : L.Holds R n n' t B) (l : L.Late z i) (e : i = n ∨ i = n') : ∃ σ, IsTestValue (L.stage R i) z.N (L.norm B i) t σ :=
  z.worth rfl (l.isSmall z.pos.1 le_self_add) (fun _ _ _ k x y z => h.add k (has_iff.1 x) (has_iff.1 y) (has_iff.1 z)) (div_nonneg h.pos.le (by simp)) fun _ q => h.le e (has_iff.1 q)

section
variable (small : ∀ e, |c e| ≤ 4 ^ n / 2)
include small

theorem dom_offset : Dom (X'.self.all.rich H') (L.pol n) (L.fits.offset c) :=
  (L.fits.dom_offset fun e => (small e).trans (half_le_self (by simp))).mono
    (by rw [pol, add_sub_cancel_right]; exact L.ample.nef)

theorem breadth_offset (i) : -4 ^ n ≤ f.breadth i (L.fits.offset c) ∧ f.breadth i (L.fits.offset c) ≤ 4 ^ n := by
  rw [f.breadth_eq, L.fits.slope_offset]; constructor <;> linarith [abs_le.1 (small (i, true)), abs_le.1 (small (i, false))]

theorem isRow_offset {j N} (br : ∀ i, 2 * 4 ^ n ≤ f.breadth i (L.pol n) ∧ f.breadth i (L.pol n) ≤ 3 * 4 ^ n) (m : j ∈ Icc 1 N) :
    L.IsRow n (2 * N) (j • L.pol n + L.fits.offset c) := by
  refine ⟨fun i => ?_, .of_le L.nef_mid (((Dom.refl L.nef_mid).smul j.cast_nonneg).congr rfl (by rw [map_add, L.fits.mid_offset, map_nsmul, mid_pol]; module))
    (Nat.cast_le.2 (by linarith only [mem_Icc.1 m]))⟩
  replace m : (1 : ℝ) ≤ j ∧ (j : ℝ) ≤ N := mod_cast mem_Icc.1 m
  rw [map_add, map_nsmul, nsmul_eq_mul]; push_cast
  constructor <;> nlinarith [br i, L.breadth_offset small i, pow_pos (four_pos (α := ℝ)) n]

end

variable {L S z} {W : WideMod Y H R} (l : L.Late z n) (w : L.IsRegular S z.M W m η) (small : ∀ e, |c e| ≤ 4 ^ n / 2)
include l w small

theorem Late.corner_defect_le_error {j} (mem : j ∈ Ico 1 (2 * z.N + z.L)) : koszulHomologyLength₃ (L.ample_pol n).axes (S.cornerAt L.fits (z.period n) c W).mod (j • L.pol n) ≤ z.error n m η := by
  refine (flaw_eq_of_iso_twist (l := L.stage R n) (M := S.free L.fits (z.period n) W) (g := L.fits.offset c) (S.nonempty_iso L.fits _ c W).some _).trans_le (l.koszulDefect_free_le_error w ⟨fun i => ?_, ?_⟩)
  · replace mem : (1 : ℝ) ≤ j ∧ (j + 1 : ℝ) ≤ (2 * z.N + z.L : ℕ) := mod_cast mem_Ico.1 mem
    rw [map_add, map_nsmul, nsmul_eq_mul]
    constructor <;> nlinarith only [mem, l.breadth i, L.breadth_offset small i, pow_pos (four_pos (α := ℝ)) n]
  exact .of_le L.nef_mid (((Dom.refl L.nef_mid).smul j.cast_nonneg).congr rfl (by rw [map_add, L.fits.mid_offset, map_nsmul, mid_pol]; module)) (Nat.cast_le.2 (mem_Ico.1 mem).2.le)

theorem Late.corner_mem_class_defect_le : IsNearlyRegularModule (L.stage R n) (2 * z.N) (S.cornerAt L.fits (z.period n) c W).mod (z.error n m η) := by
  have top : 2 * z.N + 1 ≤ z.M := by have := z.le; have := z.pos; omega
  have dom {a} (u : a ∈ (L.stage R n).window (2 * z.N)) : Dom (Y.wide.rich H) (((z.M : ℕ) : ℝ) • L.fits.mid L.h) (L.fits.mid (a + L.fits.offset c)) := by
    rw [map_add, L.fits.mid_offset, add_zero]; exact dom_of_window (window_mono (by omega) u)
  have within {a : Deg H'} (h : a ∈ (L.stage R n).window (2 * z.N)) : f.Within (z.period n) (a + L.fits.offset c) := fun i => by
    have u : 0 ≤ f.breadth i (a - L.pol n) := f.width i h.1
    have v := ((l.isRow h).breadth i).2
    have : ((2 * z.N : ℕ) + 1 : ℝ) ≤ (z.M : ℕ) := mod_cast top
    simp only [map_sub, map_add, z.cast_period] at u ⊢
    constructor <;> nlinarith only [u, v, this, l.breadth i, L.breadth_offset small i, (2 * z.N).cast_nonneg (α := ℝ), pow_pos (four_pos (α := ℝ)) n]
  refine .of_twist (l := L.stage R n) (M := S.free L.fits (z.period n) W) (g := L.fits.offset c) (S.nonempty_iso L.fits _ c W).some (fun y m => Shift.free_kill (w.kill y m))
    (fun ε p => (w.covers (z.period n) n p).mono fun θ h s e mem a u v => ?_) (fun a u => (S.len_free_le L.fits _).trans (w.len_le (dom u)))
    fun j m => l.corner_defect_le_error w small (mem_Ico.2 ⟨(mem_Icc.1 m).1, Nat.add_le_add (mem_Icc.1 m).2 z.pos.2⟩)
  obtain rfl := eq_of_equation e mem; exact h (add_right_comm ..) (within u) (within v) (dom u)

theorem Late.offset_le {a t σ γ} (k : IsTestValue (L.stage R n) z.N a t σ) (pos : 0 ≤ a * γ)
    (steady : ∀ ⦃E⦄, L.Has E → |t ((tw _ _ (L.fits.offset c)).obj E) - t E| ≤ a * γ * size (L.pol n) E) :
    |σ (S.cornerAt L.fits (z.period n) c W).mod - σ (S.free L.fits (z.period n) W)| ≤ a * (4 * (z.N * (z.L * z.error n m η)) + γ * (z.L * m)) := by
  obtain ⟨Q, r⟩ := l.exists_rounded w 1
  rw [one_mul, PNat.one_coe, Nat.cast_one, one_pow, div_one, div_one] at r
  obtain ⟨Z, u, v, near⟩ := r.near
  have x := k.twist (has_iff.2 r.has) rfl (L.fits.offset c) u v (S.nonempty_iso L.fits _ c W).some.symm fun j m =>
    (near (j • L.pol n + L.fits.offset c) ((L.dom_offset small).mono (a := j • L.pol n) (mem_window (l := L.stage R n) m).1).1 (by
      rw [← sub_sub]; refine ((L.dom_offset small).mono ?_).2
      rw [sub_sub, ← succ_nsmul]; exact nef_sub (L.ample_pol n).nef (by linarith only [mem_Icc.1 m]))).imp_right (· (L.isRow_offset small l.breadth m))
  have y := k.span (has_iff.2 r.has) u v fun j m =>
    have m := mem_window (l := L.stage R n) (Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ two_pos) m)
    (near (j • L.pol n) (nsmul_mem (L.ample_pol n).nef j) m.2).imp_right (· (l.isRow m))
  replace x := (abs_sub_le ..).trans (add_le_add x ((steady r.has).trans (mul_le_mul_of_nonneg_left r.size pos)))
  exact (abs_sub_le ..).trans ((add_le_add x ((abs_sub_comm ..).trans_le y)).trans_eq (by ring))

end Levels
end FormsAsCovers.Summit.Far.Line
