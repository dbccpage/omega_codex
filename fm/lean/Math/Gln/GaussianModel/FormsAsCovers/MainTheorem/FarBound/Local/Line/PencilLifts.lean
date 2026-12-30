import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.KernelLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ModuleExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LiftContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Robustness.Ranks FormsAsCovers.Language
open GenericFibreTheory.Rational (Spaces)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Grand.GradedComplexes (Kills)
open Lift (Frac numbers huge charge Support)
open Lift.Worlds (ruleOf)
open FormsAsCovers.Bound.Flat (Values)
open scoped Grand.GradedComplexes

variable {G B S K Λ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r L : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {V : Values} {Q : 𝔸.Mod V.R} {D : Support A} {h : G} {e η m x y : ℝ} {𝒰 : Set (Lift.Chart A)} [Fintype K]

theorem has_of (none : D.U = ∅) (inv : Lift.Inv D.charts Q) (kill : ∀ y ∈ D.kill, Kills y (𝟙 Q.obj)) (nil : ∀ y ∈ D.nil, ∃ n : ℕ, Kills (y ^ n) (𝟙 Q.obj)) : D.Has Q := by
  have zero {y : Form 𝒜} (k : Kills y (𝟙 Q.obj)) : Shear.sec y.cen y.g Q = 0 := (Category.id_comp _).symm.trans ((Lift.kills_iff (f := 𝟙 Q)).1 k)
  refine ⟨?_, inv, fun y m => zero (kill y m), fun y m => Lift.nil_iff_sec.2 ((nil y m).imp fun _ => zero)⟩
  have thin g : thin D.U D.h g Q = 0 := have : IsEmpty {s // s ∈ D.U ∧ s ∈ 𝒜 g} := ⟨fun s => none.le s.2.1⟩; Real.iSup_of_isEmpty _
  simpa only [thin] using tendsto_const_nhds

theorem size_le_charge_add_test {t} (test : D.IsTest t) (has : D.Has Q) (reg : ∀ n ∈ Icc 1 (numbers r).N, irreg Q (n • D.h) ≤ e) :
    size D.h Q ≤ 100 * (numbers r).C * ((charge D.h Q).re + t Q + 10 ^ 4 * (numbers r).C * e) := by
  have w := D.window V.R
  have ext := IsExt.id_zero Q (isZero_zero _)
  have := (mass_le_mid (D.σ V.R) 0 Q).2
  grw [lo_ext _ ext (-(1 / 5)) (0 - 7 / 5), hi_ext _ ext (1 / 5) (0 + 7 / 5), w.lo_le fun n m => neg_le_irreg.trans (reg n m), w.hi_le fun n m => pos_le_irreg.trans (reg n m),
    (D.σ V.R).mass_lo_le, (D.σ V.R).mass_hi_le, (D.σ V.R).mass_eq_zero.2 (isZero_zero _)] at this
  have pos := ((D.σ V.R).mass_nonneg _).trans (w.lo_le fun n m => neg_le_irreg.trans (reg n m))
  rw [← D.ν_eq, mul_comm 100, mul_assoc]
  refine (w.le_mass Q).trans (mul_le_mul_of_nonneg_left ?_ Lift.C_pos.le)
  linarith only [this, pos, (D.σ V.R).mass_nonneg Q, neg_le_of_abs_le (test.cls.le has), show (D.cls V.R).ν t Q = (D.σ V.R).proj 0 Q + t Q from rfl]

variable (P : K → Lift.Worlds.Part A) (w : K → Λ → ℤ) (a : ℕ → ℝ) {Z : Words.Ops (Lift.Sym A) V}

variable (L h 𝒰) in
structure Sums (𝒩 : Set (Frac A)) : Prop where
  deg (k : K) : (P k).D.h = h
  sub (k : K) : (P k).D.charts ⊆ 𝒰
  has {V : Values} {Q : 𝔸.Mod V.R} : Lift.Inv 𝒰 Q → (∀ q ∈ 𝒩, ∃ n : ℕ, Kills (q.1.s q.2 ^ n) (𝟙 Q.obj)) → ∀ k, (P k).D.Has Q
  sum {V : Values} {Q : 𝔸.Mod V.R} : (∀ k, (P k).D.Has Q) → ∑ k, ((charge h Q).re + (P k).t V Q) = ∑ j ∈ Ico 1 L, a j * Q.obj.chi (j • h)

variable (K r L) in
def pencilLiftConstant : ℝ := Fintype.card K * huge r + 2 * ∑ j ∈ Ico 1 L, |a j| + 1

theorem one_le_pencilLiftConstant : 1 ≤ pencilLiftConstant K r L a := le_add_of_nonneg_left (by have := Lift.huge_pos (r := r); positivity)

variable (Z e x y) in
structure Weighs : Prop where
  near : |(ruleOf P w).len Z - x| ≤ e
  ruleCondition : (ruleOf P w).LiftContinuousAt (3 * (ruleOf P w).C) e Z.type
  large : Fintype.card K * y ≤ 100 * (numbers r).C * (x + e)

omit [Fintype K] in
variable {P a} in
theorem abs_sum_sub_sum_le {x : ℕ → ℝ} (s : Finset K) (has : ∀ k ∈ s, (P k).D.h = h ∧ (P k).D.Has Q)
    (sum : ∀ {V : Values} {Q : 𝔸.Mod V.R}, (∀ k ∈ s, (P k).D.Has Q) → ∑ k ∈ s, ((charge h Q).re + (P k).t V Q) = ∑ j ∈ Ico 1 L, a j * Q.obj.chi (j • h))
    (near : ∀ j ∈ Ico 1 L, irreg Q (j • h) ≤ e ∧ |len ((coh 0 Q).obj (j • h)) - x j| ≤ e) : |∑ k ∈ s, (P k).expectedLength Q - ∑ j ∈ Ico 1 L, a j * x j| ≤ (∑ j ∈ Ico 1 L, |a j|) * (e + e) := by
  have total : ∑ k ∈ s, (P k).expectedLength Q = ∑ j ∈ Ico 1 L, a j * Q.obj.chi (j • h) := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun k m => (Lift.Worlds.tendsto_test (P k).test (has k m).2).const_add _) tendsto_const_nhds <| (Lift.Worlds.eventually_copy Q).mono fun _ c => by
      simpa +contextual only [fun k m => (has k m).1, charge, c.chi, NNReal.coe_one, one_mul] using sum fun k m => c.has (has k m).2
  grw [total, ← sum_sub_distrib, abs_sum_le_sum_abs, sum_mul]
  exact sum_le_sum fun j m => by grw [← mul_sub, abs_mul, abs_sub_le _ (len ((coh 0 Q).obj (j • h))), Frame.abs_chi_le, (near j m).1, (near j m).2]

variable {P a} in
theorem weighs_of {x : ℕ → ℝ} (deg : ∀ k, (P k).D.h = h) (sub : ∀ k, (P k).D.charts ⊆ 𝒰)
    (sum : ∀ {V : Values} {Q : 𝔸.Mod V.R}, (∀ k, (P k).D.Has Q) → ∑ k, ((charge h Q).re + (P k).t V Q) = ∑ j ∈ Ico 1 L, a j * Q.obj.chi (j • h))
    (far : (numbers r).N < L) (has : ∀ k, (P k).D.Has Q) (c : Carries (coh 0 Q) h e 𝒰 Z.spaces.e)
    (near : ∀ j ∈ Ico 1 L, irreg Q (j • h) ≤ e ∧ |len ((coh 0 Q).obj (j • h)) - x j| ≤ e) : Weighs (pencilLiftConstant K r L a * e) (∑ j ∈ Ico 1 L, a j * x j) (x 1) P w Z := by
  have one := near 1 (by have := (numbers r).order; simp; omega)
  have e0 := (abs_nonneg _).trans one.2
  have reg k n (m : n ∈ Icc 1 (numbers r).N) : irreg Q (n • (P k).D.h) ≤ e := deg k ▸ (near n (Icc_subset_Ico_right far m)).1
  have n k := Carries.near (D := (P k).D) (deg k ▸ c) (sub k) (has k) (reg k)
  have close := abs_sum_sub_sum_le (P := P) univ (fun k _ => ⟨deg k, has k⟩) (fun k => sum (k · (mem_univ _))) near
  refine ⟨(abs_sub_le ..).trans ((add_le_add (Lift.Worlds.abs_len_le P w n) close).trans (by rw [Lift.Worlds.ruleOf_C, pencilLiftConstant]; linarith only [e0])),
    fun _ _ X Y δ N pos onto near => (Lift.Worlds.len_le_of_near P w n (by positivity) onto near).trans ?_, ?_⟩
  · grw [← one_le_pencilLiftConstant]; linarith only [show 0 ≤ (ruleOf P w).C * (N * e) by positivity]
  have row : x 1 - e ≤ size h Q := (sub_le_of_abs_sub_le_left one.2).trans ((len_le_row ..).trans ((single_le_sum (f := fun n : ℕ => Tests.Mods.row Q (n • h))
    (fun _ _ => (isSize_row _).nonneg _) (mem_range.2 (by simp [NeZero.pos]))).trans (size_eq_sum h Q).ge))
  have := card_nsmul_le_sum univ _ _ fun k _ => row.trans ((congrArg (size · Q) (deg k)).ge.trans (size_le_charge_add_test (Lift.Worlds.isTest_limit (P k).test V) (has k) (reg k)))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at this
  have C := (numbers r).big.1
  have big := Lift.le_huge (r := r) (n := 1)
  have key : 1 + 10 ^ 6 * (numbers r).C ^ 2 ≤ 100 * (numbers r).C * huge r := by nlinarith only [C, big]
  replace C := Lift.C_pos (r := r)
  replace close := le_of_abs_le close
  simp only [Lift.Worlds.Part.expectedLength] at close
  rw [pencilLiftConstant]; linear_combination this + 100 * (numbers r).C * (close + e0) + Fintype.card K * e * key

variable {P a} in
theorem Sums.weighs {𝒩} {x : ℕ → ℝ} (s : Sums L h 𝒰 P a 𝒩) : (numbers r).N < L → (∀ k, (P k).D.Has Q) → Carries (coh 0 Q) h e 𝒰 Z.spaces.e →
    (∀ j ∈ Ico 1 L, irreg Q (j • h) ≤ e ∧ |len ((coh 0 Q).obj (j • h)) - x j| ≤ e) → Weighs (pencilLiftConstant K r L a * e) (∑ j ∈ Ico 1 L, a j * x j) (x 1) P w Z := weighs_of w s.1 s.2 s.4

variable (Q h e m 𝒰) in
structure Inside (𝒦 : Set (Form 𝒜)) {X : Spaces V.R} (ω : Lift.Sym A → (X ⟶ X)) : Prop where
  inv : Lift.Inv 𝒰 Q
  kill : ∀ y ∈ 𝒦, Kills y (𝟙 Q.obj)
  reg : ∀ n ∈ Icc 1 (numbers r).N, irreg Q (n • h) ≤ e
  small : size h Q ≤ m
  carries : Nonempty (Carries (coh 0 Q) h e 𝒰 ω)

theorem Inside.holds {𝒦 T w} {β : Lift.Bridge A} {P : Lift.Worlds.Part A} {Z : Ops (Lift.Sym A) (Spaces V.R)} (i : Inside Q P.D.h e m 𝒰 𝒦 Z.e) (eq : P.D.h = β.h)
    (close : ∀ (V : Values) {Y}, P.D.Has Y → Lift.Inv β.charts Y → β.far.Has Y → |P.t V Y - (T : ∀ V : Values, 𝔸.Mod V.R → ℝ) V Y| ≤ w * size P.D.h Y) (none : P.D.U = ∅ ∧ β.far.U = ∅)
    (sub : P.D.charts ∪ β.charts ⊆ 𝒰) (kill : P.D.kill ∪ β.far.kill ⊆ 𝒦) (nil : ∀ y ∈ P.D.nil ∪ β.far.nil, ∃ n : ℕ, y ^ n ∈ 𝒦) (pos : 0 ≤ w) (le : e ≤ η ∧ w * m ≤ η) :
    P.Holds η Z β T w :=
  ⟨eq, close, Q, ⟨Carries.near (D := β.joint P.D eq) (i.carries.some.mono le.1) sub (has_of none.1 (i.inv.mono sub) (fun y m => i.kill y (kill (.inl m)))
    fun y m => (nil y (.inl m)).imp fun _ => i.kill _) fun n m => (i.reg n m).trans le.1⟩, has_of none.2 (i.inv.mono (by simp [β.none])) (fun y m => i.kill y (kill (.inr m)))
    fun y m => (nil y (.inr m)).imp fun _ => i.kill _, by grw [i.small, le.2]⟩

variable {ι : Type} {U : Ultrafilter ι} (J : Power V.R U) {M : GrMod 𝒜 (Spaces V.R)} {X : Ops (Lift.Sym A) (Spaces V.R)}

abbrev Power.values : Values := { R := J.S }

def Carries.power (c : Carries M h e 𝒰 X.e) : Carries (M.map J.J) h e 𝒰 (J.J.map <| X.e ·) where
  fst := J.J.map c.fst
  snd := J.J.map c.snd
  row := by rw [← J.J.map_comp, c.row]
  sec x := by rw [← J.J.map_comp, c.sec]; exact J.J.map_comp ..
  frac f m := (_ ≫= (J.J.map_comp ..).symm).trans ((J.J.map_comp ..).symm.trans ((congrArg J.J.map (c.frac f m)).trans (J.J.map_comp ..)))
  first := (J.len_obj _).trans_le (by rw [J.rank_map]; exact c.first)
  second := (J.len_obj _).trans_le (by rw [J.rank_map]; exact c.second)
  inj := by rw [J.rank_map, J.rank_map]; exact c.inj

open Lift.Worlds in
theorem Power.limit_eq {C} (f : Lift.Worlds.Family (Lift.Sym A) C) : f.limit.c J.values ((onOps J.J).obj X) = f.limit.c V X :=
  tendsto_nhds_unique_of_eventuallyEq (f.tendsto_one ..) (f.tendsto_one ..) <| (eventually_iso (V := J.values) (s := 1) (s' := 1) (X := (onOps J.J).obj X) (Y := X)
    (congrArg _ ((typeOf_comap J.J X.e).trans (by simp only [J.rank_map, typeOf_eq])))).mono fun _ e => (f.sylvester _).congr e.some

theorem Shadows.abs_le {P : Lift.Worlds.Part A} {Q : 𝔸.Mod J.S} (s : Shadows 𝒰 P.D.h L η (M.map J.J) Q) (far : (numbers r).N ≤ L) (sub : P.D.charts ⊆ 𝒰) (has : P.D.Has Q)
    (pos : 0 ≤ e) (c : Carries M P.D.h e 𝒰 X.e) : |P.family.limit.c V X - P.expectedLength (V := J.values) Q| ≤ huge r * (e + η) :=
  J.limit_eq P.family (X := X) ▸ P.abs_le (V := J.values) ((s.carries (c.power J)).some.near sub has fun n m => le_add_of_nonneg_of_le pos (s.irreg n (Icc_subset_Icc_right far m)))

end FormsAsCovers.Summit.Far.Line
