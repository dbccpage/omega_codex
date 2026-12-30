import Gln.GaussianModel.ArthurParameters.BottSamelson.LefschetzFormula
import Gln.GaussianModel.ArthurParameters.BottSamelson.LoopGroup
import Gln.GaussianModel.ArthurParameters.Chow.Main
import Gln.GaussianModel.ArthurParameters.Satake.EquivariantCohomology
import Mathlib.RingTheory.PowerSeries.Exp

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety Filter Chevalley Satake Chow
open scoped LaurentSeries
variable {k P I F : Type} [Field k] [AddCommGroup P] [Fintype I] [Field F] {X : Variety k} [X.Projective]

structure Leads (x : F⸨X⸩) (j : ℤ) (c : F) : Prop where
  mem : x ∈ (loop F).pow j
  coeff : x.coeff j = c

theorem Leads.mul {x y : F⸨X⸩} {i j a b} (p : Leads x i a) (q : Leads y j b) : Leads (x * y) (i + j) (a * b) := by
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro ((Disc.mem_pow _).1 p.1) ((Disc.mem_pow _).1 q.1)
  refine ⟨Disc.mul_mem _ p.1 q.1, ?_⟩
  rw [← p.2, ← q.2, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, ← map_mul]
  simp only [Loop.coeff_τ_mul]; simp [PowerSeries.coeff_coe, -map_mul]; exact map_mul _ _ _

theorem Leads.one : Leads (1 : F⸨X⸩) 0 1 := ⟨Disc.one_mem _, by simp⟩

variable [CharZero F] (φ : P →+ F)

def expChar : AddChar P F⸨X⸩ :=
  ⟨fun p => (PowerSeries.rescale (φ p) (PowerSeries.exp F) : PowerSeries F), by simp, fun _ _ => by rw [map_add, ← PowerSeries.exp_mul_exp_eq_exp_add, map_mul]⟩

theorem coeff_expChar (p) (j : ℤ) : (expChar φ p).coeff j = if j < 0 then 0 else φ p ^ j.natAbs / j.natAbs.factorial := by
  simp [expChar, PowerSeries.coeff_coe, div_eq_mul_inv]

variable {φ} in
theorem expChar_injective (inj : Function.Injective φ) : Function.Injective (expChar φ) := fun _ _ e => inj (by simpa [coeff_expChar] using congr(($e).coeff 1))

theorem leads_exp (p) : Leads (expChar φ p) 0 1 := ⟨Loop.mem_pow.2 (by simp +contextual [coeff_expChar]), by simp [coeff_expChar]⟩

theorem leads_exp_sub (p) : Leads (expChar φ p - 1) 1 (φ p) :=
  ⟨Loop.mem_pow.2 fun j l => by obtain rfl | l := (show j ≤ 0 by omega).eq_or_lt; exacts [by simp [coeff_expChar], by simp [coeff_expChar, l, l.ne]], by simp [coeff_expChar]⟩

namespace Action.Fixed
variable [DecidableEq P] [IsAddTorsionFree P] {T : Action P X} (Z : T.Fixed I) {φ} (inj : Function.Injective φ) {y : T.stack.Point}

theorem point_lt {y z : T.stack.Point} (h : y < z) : T.point y < T.point z := h

theorem eq_pt_or (y : T.stack.Point) (i) : (∃ j, y = Z.pt j) ∨ ∃ g, ∃ a ∈ T.part g, a ∉ y.ideal ∧ Z.wt i g ≠ 0 := by
  obtain ⟨j, lim⟩ := Z.limit y
  refine or_iff_not_imp_right.2 fun no => ⟨j, Point.ext <| Ideal.ext fun a => (y.homog.out.mem_iff _).trans <| .symm <| ((Z.pt j).homog.out.mem_iff _).trans <| forall_congr' fun g => ?_⟩
  push Not at no
  have unit (g : X.G × P) (c : g.1 ∈ (Z.v j).pt.cone) : Z.wt j g = Z.wt i g := by
    obtain ⟨p, u, m, ne⟩ := T.exists_part_notMem c
    rw [Coords.mem_pt _ (T.part_le _ m)] at ne
    simpa [Z.wt_mk] using (Z.wt_eq_zero m ne).trans (no _ u m (mt (lim _ u m (Z.wt_eq_zero m ne)).1 ne)).symm
  obtain ⟨h, c₁, c₂⟩ := (Z.v j).pt.exists_add_mem_cone g.1
  have e : Z.wt j g = Z.wt i g := by have := unit (g + (h, 0)) c₂; rwa [map_add, map_add, unit (h, 0) c₁, add_left_inj] at this
  obtain ⟨a, m⟩ := DirectSum.decompose T.stack.deg a g
  have := lim g a m; have := e ▸ no g a m; have := Z.wt_eq_zero (i := j) m
  rw [Z.mem_pt m]; tauto

theorem term_mem (i) (d : ℕ) : ∀ V : T.stack.Mod, V.IsCoherentSupportedIn {y | (T.point y).dim < d} → Z.term (expChar_injective inj) i V ∈ (loop F).pow (1 - d) := by
  classical
  have add := Z.isAdditive_term (expChar_injective inj) i
  have on (x : T.stack.Point) : x.sheaf.IsCoherentSupportedIn .univ := x.over.on.mono (Set.subset_univ _)
  induction d using Nat.strong_induction_on with | _ d ih
  refine fun V o => add.mem (o.mono (Set.subset_univ _)) _ fun y m g => ?_
  have lt : (T.point y).dim < d := o.2 m
  rw [Z.term_twist _ (on y)]
  refine Disc.mul_mem _ (k := -(T.point y).dim) (leads_exp φ _).1 ?_
  by_cases le : y ≤ Z.pt i
  swap; rw [Z.term_eq_zero _ (on y) (mt (y.over.on.2 ·) le)]; exact zero_mem _
  obtain ⟨j, rfl⟩ | ⟨g, a, mem, no, ne⟩ := Z.eq_pt_or y i
  · rw [Z.term_pt]; split_ifs; exacts [Disc.pow_anti _ (by omega) (Disc.one_mem _), zero_mem _]
  let f := y.sheaf.mul ⟨g, a, mem⟩
  have e := add.exact f (Mod.toQuot _ f.hom.range) ((on y).twist _)
    (mul_right_injective₀ (M₀ := T.stack.A ⧸ y.ideal) (mt Ideal.Quotient.eq_zero_iff_mem.1 no)) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  have := ih _ lt (Mod.coker f) ⟨(((on y).twist _).quot _).1, fun z m => Point.dim_lt <| point_lt <| lt_of_le_of_ne (((y.over.on.twist _).quot _).2 m) <| by
    rintro rfl; exact (Module.notMem_support_iff' (M := Mod.coker f) (p := y.toSpec)).2 (Quot.ind fun v => ⟨a, no, (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩⟩) m⟩
  rw [← sub_eq_of_eq_add' e, Z.term_twist _ (on y), ← sub_one_mul] at this
  generalize Z.term (expChar_injective inj) i y.sheaf = x at this ⊢
  refine Loop.mem_pow.2 fun j l => by_contra fun z => ?_
  have p := (leads_exp_sub φ (Z.wt i g)).mul (y := x) ⟨Loop.mem_pow.2 fun _ => HahnSeries.coeff_eq_zero_of_lt_order, rfl⟩
  refine mul_ne_zero ((map_ne_zero_iff φ inj).2 ne) (mt HahnSeries.coeff_order_eq_zero.1 (HahnSeries.ne_zero_of_coeff_ne_zero z)) (p.2.symm.trans (Loop.mem_pow.1 this _ ?_))
  have := HahnSeries.order_le_of_coeff_ne_zero z; omega

def mult (y : T.stack.Point) (i : I) : F := (Z.term (expChar_injective inj) i y.sheaf).coeff (-(T.point y).dim)

theorem leads_term (y i) : Leads (Z.term (expChar_injective inj) i y.sheaf) (-(T.point y).dim) (Z.mult inj y i) :=
  ⟨by simpa using Z.term_mem inj i ((T.point y).dim + 1) _ (y.over.on.mono fun z l => Nat.lt_succ_of_le (Point.dim_anti (show T.point y ≤ T.point z from l))), rfl⟩

theorem mult_eq_zero {i} (no : ¬y ≤ Z.pt i) : Z.mult inj y i = 0 := by
  rw [mult, Z.term_eq_zero _ (y.over.on.mono (Set.subset_univ _)) (mt (y.over.on.2 ·) no)]; rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] [IsAlgClosed k] {φ : P →+ Frac ι} (inj : Function.Injective φ)

theorem hasValue_mult (zero : ∀ p, HasValue (MvPolynomial.aeval 0) (φ p) (0 : ℂ)) (y : T.stack.Point) (Q : Sym X.G) :
    HasValue (MvPolynomial.aeval 0) (∑ i, Z.mult inj y i * Sym.lift (φ.comp ((Z.wt i).comp (.inl _ _))) Q) (degree (.single (T.point y) 1) Q) := by
  let S (l : List X.G) (g) := ∑ i, Z.term (expChar_injective inj) i y.sheaf * expChar φ (Z.wt i g) * (l.map fun h => expChar φ (Z.wt i (h, 0)) - 1).prod
  have key (l : List X.G) (j : ℤ) : ∀ g, ∀ᶠ n : ℕ in atTop, HasValue (MvPolynomial.aeval 0) ((S l (g + n • deep P X)).coeff j)
      (if j = 0 then ((l.foldr fwdDiff (T.point y).sheaf.euler (g + n • deep P X).1 : ℤ) : ℂ) else 0) := by
    induction l with
    | nil =>
      intro g
      filter_upwards [Z.expands (expChar_injective inj) y.over g, (polarises_deep (P := P)).eventually_good (T.point y).sheaf g.1] with n e good
      obtain ⟨c, p, q⟩ := ranks_quot y.ideal (g + n • deep P X)
      simp only [S, List.map_nil, List.prod_nil, mul_one, ← e, char, dims_eq p, Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum, List.foldr_nil]
      rw [show (T.point y).sheaf.euler (g + n • deep P X).1 = _ from good.euler.trans congr(Nat.cast $q.symm)]
      have (p : _) : HasValue (MvPolynomial.aeval 0) ((expChar φ p).coeff j) (if j = 0 then 1 else 0 : ℂ) := by
        rw [coeff_expChar]
        obtain l | rfl | l := lt_trichotomy j 0
        exacts [by simpa [l, l.ne] using .zero, by simpa using .one,
          by simpa [l.not_gt, l.ne', Algebra.smul_def, div_eq_inv_mul] using ((zero p).pow j.natAbs).smul (j.natAbs.factorial : ℂ)⁻¹]
      simpa [Finsupp.sum, Nat.cast_smul_eq_nsmul] using HasValue.sum c.support fun p _ => (this p).smul (c p)
    | cons h l ih =>
      intro g
      filter_upwards [ih (g + (h, 0)), ih g] with n p q
      rw [add_right_comm] at p
      convert p.sub q using 1
      · rw [← HahnSeries.coeff_sub, ← Finset.sum_sub_distrib]
        exact congrArg (HahnSeries.coeff · j) (Finset.sum_congr rfl fun _ _ => by rw [map_add _ _ (h, 0), AddChar.map_add_eq_mul, List.map_cons, List.prod_cons]; ring)
      · split_ifs <;> simp [fwdDiff]
  suffices ∀ l : List X.G, HasValue (MvPolynomial.aeval 0) (∑ i, Z.mult inj y i * Sym.lift (φ.comp ((Z.wt i).comp (.inl _ _))) ((l.map c₁).prod * Q))
    (degree (.single (T.point y) 1) ((l.map c₁).prod * Q)) by simpa using this []
  induction Q using Sym.induction with
  | add _ _ p q => exact fun l => by simpa only [mul_add, map_add, Finset.sum_add_distrib] using (p l).add (q l)
  | smul c _ p => exact fun l => by simpa only [mul_smul_comm, map_smul, Finset.smul_sum] using (p l).smul c
  | mul g _ p => exact fun l => by simpa only [List.map_cons, List.prod_cons, mul_comm (c₁ g) (List.prod _), mul_assoc] using p (g :: l)
  | one =>
    intro l
    obtain ⟨n, h⟩ := (key l (-(T.point y).dim + 0 + l.length) 0).exists
    convert h using 1
    · rw [HahnSeries.coeff_sum, mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_one (Z.mult _ _ _)]
      refine (((Z.leads_term inj y i).mul (leads_exp φ _)).mul ?_).2.symm
      clear h
      induction l with
      | nil => simpa using .one
      | cons g l ih => simpa [add_comm] using (leads_exp_sub φ _).mul ih
    · rw [mul_one, degree_single]; push_cast
      refine ite_congr (propext (by omega)) (fun e => congrArg _ ?_) fun _ => rfl
      have := congr_fun ((T.point y).over.on.coherent.fwdDiff_euler ((0 + n • deep P X).1 :: l) fun _ m =>
        (Point.dim_anti ((T.point y).over.on.supp m)).trans_lt (by simp; omega)) 0
      exact (sub_eq_zero.1 this).symm.trans (congrArg _ (zero_add _))

end Action.Fixed
end ArthurParameters.Word
