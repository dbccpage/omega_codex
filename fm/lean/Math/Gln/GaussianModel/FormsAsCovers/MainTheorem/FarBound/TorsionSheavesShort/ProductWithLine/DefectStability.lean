import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.FreeCoverRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.KoszulProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N A : Y.Mod H} [HasLengths M] [HasLengths N] [HasLengths A]
  {k : ℕ} {z : Fin k → Subring.center (Y.all.Alg H)} {a b e v w : Deg H} {η : ℝ}

variable (M) in
theorem hasRows : FormsAsCovers.Rate.Fast.HasRows M := fun _ => Rk.ne_top _ _

variable (M z) in
abbrev fault (e a : Deg H) : ℝ := Products.Rough.submoduleKoszulLength z e (⊤ : Products.GradedSubmodules M) a

section
variable (deg : ∀ i, (z i).1 ∈ Y.all.deg H e)
include deg

theorem kos_eq_fault : Link.kos Rk M z e a = .ofReal (fault M z e a) := (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm.trans <| congrArg _ <| by
  have x := Products.Rough.ex_of_le (show (Link.differential M z e a).range ≤ (Link.differential M z e a).ker from fun _ ⟨v, e⟩ => e ▸ Products.Rough.diff_diff deg v)
  have y := Products.Rough.dim_range_eq_sub_dim_ker (Link.differential M z e a)
  rw [fault, Products.Rough.submoduleKoszulLength, show Products.Rough.chains (k := k) e (⊤ : Products.GradedSubmodules M) 0 a = ⊤ from eq_top_iff.2 fun _ _ _ _ => by simp only [zero_le, ite_true]; trivial,
    Products.Rough.homol, Submodule.map_top]
  exact x.trans (show _ = _ - 2 * dm (Link.differential M z e a).range by linarith only [y])

theorem fault_near (f : M ⟶ N) (h : ∀ n ≤ k, dm (f.app (a + n • e)).hom.ker + ex ⊤ (f.app (a + n • e)).hom.range ≤ η) : |fault M z e a - fault N z e a| ≤ 2 ^ k * η := by
  have x := abs_le.1 (Products.Rough.abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (le_top : Products.GradedSubmodules.map f ⊤ ≤ _) a)
  have y := le_of_abs_le (Products.Rough.abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (bot_le : _ ≤ Products.Rough.pre f ⊥) a)
  have both := Products.Rough.submoduleKoszulLength_map_two_of_three deg f ⊤ a
  have sum := Finset.sum_le_card_nsmul (.univ : Finset (Finset (Fin k))) (fun T => ex ((Products.Rough.pre f ⊥).1 (a + T.card • e)) ((⊥ : Products.GradedSubmodules M).1 _) +
    ex ((⊤ : Products.GradedSubmodules N).1 (a + T.card • e)) ((Products.GradedSubmodules.map f ⊤).1 _)) η fun T _ => (congrArg (_ + ex ⊤ ·) (Submodule.map_top _)).trans_le (h _ (card_finset_fin_le T))
  rw [Finset.sum_add_distrib, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at sum
  rw [top_inf_eq] at both; rw [Products.Rough.submoduleKoszulLength_bot] at y
  exact abs_le.2 ⟨by linarith only [x, y, both.2.2, sum], by linarith only [x, y, both.1, sum]⟩

end

theorem fault_le (𝔸 : Axes (Y.all.deg H) d) (a) : fault M 𝔸.cen 𝔸.h a ≤ Ranks.koszulHomologyLength₃ 𝔸 (sp (hasRows M)) a := by
  have key {N : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)} (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι) (a) (_ : IsIso (u.app a)) : IsIso ((toQuot _).map ((Frame.liftToModuleHom u).app a)) :=
    ((toQuot _).map_comp ((Frame.toPoints _).app _) ((Frame.points _).map (u.app a))).symm ▸ IsIso.comp_isIso' inferInstance ((Frame.points _ ⋙ toQuot _).map_isIso (u.app a))
  have null (a) := Products.Rough.lens_of_iso _ (key (N := sp (hasRows M)) (𝟙 _) a (IsIso.id _))
  rw [← Products.Rough.koszulDefect_top_rowModule]
  exact sub_nonpos.1 ((le_of_abs_le (fault_near (M := M) (z := 𝔸.cen) (η := 0) 𝔸.mem (Frame.liftToModuleHom (M := M) (N := sp (hasRows M)) (𝟙 _)) fun _ _ => add_nonpos (null _).1.le (null _).2.le)).trans_eq (mul_zero _))

omit [HasLengths M] [HasLengths N] in
theorem hom_mul {s} (f : M ⟶ N) (v) : f.app b (Summit.Model.Over.mul M a b s v) = Summit.Model.Over.mul N a b s (f.app a v) := congr($(f.comm a b _) v)

theorem ker_eq (s) : dm (Summit.Model.Over.mul M a b s).hom.ker = dim M a - Summit.Model.reach M a b s := eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (Products.Rough.dim_range_eq_sub_dim_ker _))

theorem ker_le (i : N ⟶ M) (inj : Function.Injective (i.app a).hom) (s) : dim N a - Summit.Model.reach N a b s ≤ dim M a - Summit.Model.reach M a b s := by
  rw [← ker_eq, ← ker_eq]
  exact (Products.Rough.ex_mono (fun v (m : _ = _) => (hom_mul i v).symm.trans ((congrArg _ m).trans (map_zero _))) (LinearMap.ker_eq_bot.2 inj).le).trans
    (Products.Rough.ex_comap_le (i.app a).hom (Summit.Model.Over.mul M a b s).hom.ker ⊥)

theorem loss_between (π : A ⟶ N) (i : N ⟶ M) (onto : Function.Surjective (π.app b).hom) (inj : Function.Injective (i.app a).hom) (s) :
    Summit.Model.Over.loss N a b s ≤ dim M a - Summit.Model.reach M a b s + Summit.Model.Over.loss A a b s := add_le_add ((ker_eq s).trans_le (ker_le i inj s)) <|
  le_add_of_nonneg_of_le ENNReal.toReal_nonneg <| (Products.Rough.ex_mono (fun v _ => (onto v).imp fun _ => .intro trivial)
    (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (hom_mul π v).symm⟩)).trans (Products.Rough.ex_map_le (π.app b).hom ⊤ (Summit.Model.Over.mul A a b s).hom.range)

theorem loss_shift_le_add (v0 : 0 ≤ v.1) (w0 : 0 ≤ w.1) :
    Summit.Model.Over.loss M (a + v) (a + v + w) 1 ≤ Summit.Model.Over.loss M a (a + (v + w)) 1 + Summit.Model.Over.loss M a (a + v) 1 := by
  rw [← isoError_act (hasRows M) rfl, ← isoError_act (hasRows M) (add_assoc a v w).symm, ← isoError_act (hasRows M) rfl]
  refine (isoError_right_le ((sp (hasRows M)).act a (a + v) (Y.all.of v 1)) _).trans_eq ?_
  rw [GrMod.act_comp _ (by simpa using of_mem (F := Y.all) v 1), ← of_mul (Y.all.one w0) (Y.all.one v0) (add_comm w v), one_mul]

variable (M) in
def equation (w0 : 0 ≤ w.1) : M ⟶ M.twist w := Covers.homOf (fun a => (Summit.Model.Over.mul M a (a + w) 1).hom) fun a b s m v => by
  have one (a : Deg H) : 1 ∈ Y.all.sec ↑(a + w - a) := Y.all.one (by rwa [add_sub_cancel_left])
  rw [Covers.mul_twist]
  exact (Summit.Model.Over.mul_mul m (one b) v).trans (.trans (by rw [one_mul, mul_one]) (Summit.Model.Over.mul_mul (one a) (show s ∈ _ by rwa [add_sub_add_right_eq_sub]) v).symm)

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_fault (L : ℕ) : ∃ K ≥ L, ∃ C > (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} [HasLengths M] {p e η} (am : IsAmple (Y.all.rich H) p)
    (more : IsAmple (Y.all.rich H) (p + e)), 0 ≤ e.1 → 0 ≤ η → (∀ i ∈ Finset.Icc 1 K, fault M am.axes.cen p (i • p) ≤ η ∧ ∀ j ≤ K, Summit.Model.Over.loss M (i • p) (i • p + j • e) 1 ≤ η) →
      ∀ i ∈ Finset.Icc 1 L, ∀ j ≤ L, Ranks.koszulHomologyLength₃ more.axes (sp (hasRows M)) (i • p + j • e) ≤ C * η := by
  obtain ⟨m, eq⟩ : ∃ m, (d + 1 + (d + 1) + 1) * (d + 1 + 1 + (d + 1) + 1) = m := ⟨_, rfl⟩
  refine ⟨L + (m + (d + 1)), le_self_add, 2 ^ m * (2 ^ (d + 1) + 2), by positivity, fun {P _ X Y H M _ p e η} am more e0 η0 h i mi j mj => (Values.flaw_spaces_le_flaw_top more.axes _).trans ?_⟩
  simp only [Finset.mem_Icc] at h mi
  have pos : 0 ≤ 2 ^ (d + 1) * η := by positivity
  have key := Link.kos_product Rk (M := M) (y := am.axes.cen) (w := ![Y.all.cen e 1]) (z := more.axes.cen) (g := p) (g' := e) (p := p + e) (η := .ofReal ((2 ^ (d + 1) + 2) * η))
    (Ω := fun n => {a | ∃ i j, (1 ≤ i ∧ i + n ≤ L + m ∧ j + n ≤ L + m) ∧ i • p + j • e = a}) am.axes.mem (Fin.forall_fin_one.2 (of_mem ..)) more.axes.mem
    (fun i => Fin.forall_fin_one.2 (mem_span (A := Y.all.rich H) (𝔸' := more.axes) more.nef (by rw [more.axes_h, sub_self]; exact zero_mem _)
      (SetLike.pow_mem_graded (d + 1) (SetLike.mul_mem_graded (i := p) (am.axes.mem i) (of_mem e 1))))) ⟨?_, ?_⟩ ?_ eq _ ⟨i, j, by omega, rfl⟩
  · rwa [kos_eq_fault more.axes.mem, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← mul_assoc] at key
  all_goals clear eq
  · exact fun _ _ l _ ⟨i, j, k, e⟩ => ⟨i, j, by omega, e⟩
  · rintro g o n _ ⟨i, j, k, rfl⟩
    obtain o | o | (o : _ = _) := o <;> rw [o]
    exacts [⟨i + 1, j, by omega, by module⟩, ⟨i, j + 1, by omega, by module⟩, ⟨i + 1, j + 1, by omega, by module⟩]
  rintro _ ⟨i, j, k, rfl⟩
  have j0 : 0 ≤ (j • e).1 := nsmul_nonneg e0 j
  constructor
  · rw [kos_eq_fault (e := p) am.axes.mem]
    have near := neg_le_of_abs_le (fault_near (z := am.axes.cen) (e := p) (a := i • p) (η := η) am.axes.mem (equation M j0) fun n l => add_nsmul p i n ▸ (h (i + n) (by omega)).2 j (by omega))
    rw [show fault (M.twist (j • e)) am.axes.cen p (i • p) = fault M am.axes.cen p (i • p + j • e) from Products.Rough.submoduleKoszulLength_twist (Z := ⊤)] at near
    exact ENNReal.ofReal_le_ofReal (by linarith only [near, (h i (by omega)).1, η0])
  have loss := (loss_shift_le_add (M := M) (a := i • p) j0 e0).trans (add_le_add (succ_nsmul e j ▸ (h i (by omega)).2 (j + 1) (by omega)) ((h i (by omega)).2 j (by omega)))
  rw [Summit.Model.Over.loss, Summit.Model.Over.mul, add_sub_cancel_left] at loss
  refine (Link.kos_single Rk (of_mem ..)).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal (loss.trans (by linarith only [pos]))))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal (Rk.ne_top _ _), ENNReal.ofReal_toReal (Rk.ne_top _ _)]; rfl

end FormsAsCovers.Summit.Far.Spare
