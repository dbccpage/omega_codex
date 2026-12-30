import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinate

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace LinearFactorNoRoot

variable (p : ℕ) [hp : Fact p.Prime]

theorem charP_cl : CharP (HE.Cl (RatFunc (ZMod p))) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p

theorem iter {x : HE.Cl (RatFunc (ZMod p))} {n : ℕ} (h : x ^ (p ^ n) = x) (k : ℕ) :
    x ^ (p ^ (n * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

def kF : Subfield (HE.Cl (RatFunc (ZMod p))) where
  carrier := HE.kSet (K := RatFunc (ZMod p)) p
  mul_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [mul_pow, iter p hxa b, mul_comm a b, iter p hyb a]
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    have := charP_cl p
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [add_pow_char_pow, iter p hxa b, mul_comm a b, iter p hyb a]
  zero_mem' := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  neg_mem' := by
    rintro x ⟨a, ha, hxa⟩
    have := charP_cl p
    refine ⟨a, ha, ?_⟩
    have := sub_pow_char_pow (0 : HE.Cl (RatFunc (ZMod p))) x (p := p) (n := a)
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hxa] at this
    simpa using this
  inv_mem' := by
    rintro x ⟨a, ha, hxa⟩
    exact ⟨a, ha, by rw [inv_pow, hxa]⟩

theorem mem_kF {x : HE.Cl (RatFunc (ZMod p))} : x ∈ kF p ↔ x ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
  Iff.rfl

theorem poly_mem (S : Subfield (HE.Cl (RatFunc (ZMod p))))
    (hk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ S) (hz : HE.ratFuncVariableInClosure (F := ZMod p) ∈ S)
    (P : (ZMod p)[X]) :
    algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P) ∈ S := by
  have hC : ∀ a : ZMod p, algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C a)) ∈ S := by
    intro a
    apply hk
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, ← map_pow, ← map_pow, ← map_pow, ZMod.pow_card]
  induction P using Polynomial.induction_on with
  | C a => exact hC a
  | add f g hf hg => rw [map_add, map_add]; exact S.add_mem hf hg
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    refine S.mul_mem ih ?_
    rw [RatFunc.algebraMap_X]
    exact hz

theorem ratFunc_mem (S : Subfield (HE.Cl (RatFunc (ZMod p))))
    (hk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ S) (hz : HE.ratFuncVariableInClosure (F := ZMod p) ∈ S)
    (r : RatFunc (ZMod p)) : algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) r ∈ S := by
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact S.div_mem (poly_mem p S hk hz _) (poly_mem p S hk hz _)

theorem constantExtension_sub_aux {y : HE.Cl (RatFunc (ZMod p))} (hy : y ∈ HE.kz (F := ZMod p) p) :
    y ∈ IntermediateField.adjoin (kF p) {HE.ratFuncVariableInClosure (F := ZMod p)} := by
  let S := (IntermediateField.adjoin (kF p) {HE.ratFuncVariableInClosure (F := ZMod p)}).toSubfield
  have hk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ S := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin (kF p) {HE.ratFuncVariableInClosure (F := ZMod p)})
      (⟨x, hx⟩ : kF p)
  have hz : HE.ratFuncVariableInClosure (F := ZMod p) ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  let T' : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
    { S with algebraMap_mem' := ratFunc_mem p S hk hz }
  have hle : HE.kz (F := ZMod p) p ≤ T' := IntermediateField.adjoin_le_iff.2 fun x hx => hk x hx
  exact hle hy

theorem intDegree_pow {K : Type} [Field K] (r : RatFunc K) (hr : r ≠ 0) :
    ∀ n : ℕ, (r ^ n).intDegree = n * r.intDegree
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hr) hr, intDegree_pow r hr n]
    push_cast; ring

theorem no_root (q : ℕ) (hq : 2 ≤ q) {c : HE.Cl (RatFunc (ZMod p))}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) {y : HE.Cl (RatFunc (ZMod p))}
    (hy : y ∈ HE.kz (F := ZMod p) p) : y ^ q ≠ HE.ratFuncVariableInClosure (F := ZMod p) - c := by
  intro hyq
  have ht := transcendental_X_of_subset_kSet p (kF p) (fun x hx => hx)
  let e := RatFunc.algEquivOfTranscendental (HE.ratFuncVariableInClosure (F := ZMod p)) ht
  have hy' := constantExtension_sub_aux p hy
  let c' : kF p := ⟨c, hc⟩
  have he : e (RatFunc.X - RatFunc.C c') = ⟨y, hy'⟩ ^ q := by
    have h1 : ((e RatFunc.X : _) : HE.Cl (RatFunc (ZMod p))) = HE.ratFuncVariableInClosure :=
      RatFunc.algEquivOfTranscendental_X _ _
    apply Subtype.ext
    rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    change ((e RatFunc.X : _) : HE.Cl (RatFunc (ZMod p))) - c = y ^ q
    rw [h1, hyq]
  set r := e.symm ⟨y, hy'⟩ with hr
  have hrq : r ^ q = RatFunc.X - RatFunc.C c' := by
    apply e.injective
    rw [map_pow, hr, AlgEquiv.apply_symm_apply, he]
  have hX : RatFunc.X - RatFunc.C c' = algebraMap (kF p)[X] (RatFunc (kF p)) (Polynomial.X - Polynomial.C c') := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hd1 : (RatFunc.X - RatFunc.C c' : RatFunc (kF p)).intDegree = 1 := by
    rw [hX, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]; rfl
  have hr0 : r ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (by omega)] at hrq
    rw [← hrq] at hd1
    simp at hd1
  have := intDegree_pow r hr0 q
  rw [hrq, hd1] at this
  rcases le_or_gt r.intDegree 0 with h | h
  · nlinarith
  · nlinarith

end LinearFactorNoRoot
end G
end PadicSections
