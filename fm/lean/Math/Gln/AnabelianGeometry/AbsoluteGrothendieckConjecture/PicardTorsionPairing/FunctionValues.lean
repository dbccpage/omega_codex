import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.NormConorm

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem val_uniq (V : Place k F) {f : F} {c d : k} (hc : V.1.valuation (f - algebraMap k F c) < 1)
    (hd : V.1.valuation (f - algebraMap k F d) < 1) : c = d := by
  by_contra h
  have h1 : V.1.valuation (algebraMap k F (c - d)) < 1 := by
    have e : algebraMap k F (c - d) = (f - algebraMap k F d) - (f - algebraMap k F c) := by rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hc)
  rw [val_lt_one_iff, ord_const] at h1
  rcases h1 with h1 | h1
  · exact h (sub_eq_zero.1 ((algebraMap k F).injective (by rw [h1, map_zero])))
  · omega

theorem val_eq (V : Place k F) {f : F} {c : k} (hc : V.1.valuation (f - algebraMap k F c) < 1) : val V f = c := by
  unfold val
  rw [dif_pos ⟨c, hc⟩]
  exact val_uniq V (Exists.choose_spec (⟨c, hc⟩ : ∃ c : k, V.1.valuation (f - algebraMap k F c) < 1)) hc

theorem val_spec (V : Place k F) {f : F} (hf : 0 ≤ ord V f) : V.1.valuation (f - algebraMap k F (val V f)) < 1 := by
  obtain ⟨c, hc⟩ := exists_value_thm V ((mem_iff_ord V f).2 hf)
  rw [val_eq V hc]; exact hc

theorem val_const (V : Place k F) (c : k) : val V (algebraMap k F c) = c := val_eq V (by simp)

theorem val_one (V : Place k F) : val V (1 : F) = 1 := by simpa using val_const V (1 : k)

theorem val_zero (V : Place k F) : val V (0 : F) = 0 := by simpa using val_const V (0 : k)

theorem val_add (V : Place k F) {f g : F} (hf : 0 ≤ ord V f) (hg : 0 ≤ ord V g) : val V (f + g) = val V f + val V g := by
  refine val_eq V ?_
  have e : f + g - algebraMap k F (val V f + val V g) =
      (f - algebraMap k F (val V f)) + (g - algebraMap k F (val V g)) := by rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (val_spec V hf) (val_spec V hg))

theorem val_mul (V : Place k F) {f g : F} (hf : 0 ≤ ord V f) (hg : 0 ≤ ord V g) : val V (f * g) = val V f * val V g := by
  refine val_eq V ?_
  have e : f * g - algebraMap k F (val V f * val V g) =
      (f - algebraMap k F (val V f)) * g + algebraMap k F (val V f) * (g - algebraMap k F (val V g)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le (val_spec V hf) ((V.1.valuation_le_one_iff g).2 ((mem_iff_ord V g).2 hg))
  · rw [Valuation.map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (val_spec V hg) ((V.1.valuation_le_one_iff _).2 (V.2.1 _))

theorem val_eq_zero (V : Place k F) {f : F} (hf : 1 ≤ ord V f) : val V f = 0 :=
  val_eq V (by rw [map_zero, sub_zero, val_lt_one_iff]; exact Or.inr hf)

theorem val_ne_zero (V : Place k F) {f : F} (h0 : f ≠ 0) (hf : ord V f = 0) : val V f ≠ 0 := fun h => by
  have := val_spec V hf.ge
  rw [h, map_zero, sub_zero, val_lt_one_iff] at this
  rcases this with h1 | h1
  · exact h0 h1
  · omega

theorem val_inv (V : Place k F) {f : F} (h0 : f ≠ 0) (hf : ord V f = 0) : val V f⁻¹ = (val V f)⁻¹ := by
  have := val_mul V (f := f) (g := f⁻¹) hf.ge (by rw [ord_inv, hf, neg_zero])
  rw [mul_inv_cancel₀ h0, val_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem val_pow (V : Place k F) {f : F} (hf : 0 ≤ ord V f) (n : ℕ) : val V (f ^ n) = val V f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_one]
  | succ n ih => rw [pow_succ, pow_succ, val_mul V (by rw [ord_pow]; positivity) hf, ih]

theorem val_zpow (V : Place k F) {f : F} (h0 : f ≠ 0) (hf : ord V f = 0) (n : ℤ) : val V (f ^ n) = val V f ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, val_pow V hf.ge]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      val_inv V (pow_ne_zero _ h0) (by rw [ord_pow, hf, mul_zero]), val_pow V hf.ge]

def IsUnitOnSupport (f : F) (D : Dv k F) : Prop := f ≠ 0 ∧ ∀ V : Place k F, D V ≠ 0 → ord V f = 0

theorem ev_eq (f : F) {D : Dv k F} {S : Finset (Place k F)} (h : D.support ⊆ S) :
    ev f D = ∏ V ∈ S, val V f ^ D V := Finsupp.prod_of_support_subset D h _ fun _ _ => zpow_zero _

theorem ev_zero (f : F) : ev f (0 : Dv k F) = 1 := Finsupp.prod_zero_index

theorem ev_single (f : F) (V : Place k F) (n : ℤ) : ev f (Finsupp.single V n) = val V f ^ n :=
  Finsupp.prod_single_index (zpow_zero _)

theorem ev_ne_zero {f : F} {D : Dv k F} (h : IsUnitOnSupport f D) : ev f D ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun V hV => zpow_ne_zero _ (val_ne_zero V h.1 (h.2 V (Finsupp.mem_support_iff.1 hV)))

theorem ev_add {f : F} {D E : Dv k F} (hD : IsUnitOnSupport f D) (hE : IsUnitOnSupport f E) : ev f (D + E) = ev f D * ev f E := by
  classical
  rw [ev_eq f (Finsupp.support_add (g₁ := D) (g₂ := E)), ev_eq f (D := D) Finset.subset_union_left,
    ev_eq f (D := E) Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun V hV => zpow_add₀ (val_ne_zero V hD.1 ?_) _ _
  rcases Finset.mem_union.1 hV with h | h
  · exact hD.2 V (Finsupp.mem_support_iff.1 h)
  · exact hE.2 V (Finsupp.mem_support_iff.1 h)

theorem ev_zsmul (f : F) (D : Dv k F) (n : ℤ) : ev f (n • D) = ev f D ^ n := by
  rw [ev_eq f (Finsupp.support_smul (b := n) (g := D)), ev_eq f (D := D) subset_rfl, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun V _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem ev_nsmul (f : F) (D : Dv k F) (n : ℕ) : ev f (n • D) = ev f D ^ n := by
  rw [← natCast_zsmul, ev_zsmul, zpow_natCast]

theorem ev_neg (f : F) (D : Dv k F) : ev f (-D) = (ev f D)⁻¹ := by
  rw [← neg_one_zsmul, ev_zsmul, zpow_neg_one]

theorem ev_mul {f g : F} {D : Dv k F} (hf : IsUnitOnSupport f D) (hg : IsUnitOnSupport g D) : ev (f * g) D = ev f D * ev g D := by
  rw [ev_eq _ (D := D) subset_rfl, ev_eq _ (D := D) subset_rfl, ev_eq _ (D := D) subset_rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun V hV => ?_
  have h := Finsupp.mem_support_iff.1 hV
  rw [val_mul V (hf.2 V h).ge (hg.2 V h).ge, mul_zpow]

theorem ev_zpow {f : F} {D : Dv k F} (hf : IsUnitOnSupport f D) (n : ℤ) : ev (f ^ n) D = ev f D ^ n := by
  rw [ev_eq _ (D := D) subset_rfl, ev_eq _ (D := D) subset_rfl, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun V hV => ?_
  rw [val_zpow V hf.1 (hf.2 V (Finsupp.mem_support_iff.1 hV)), ← zpow_mul, ← zpow_mul, mul_comm]

theorem ev_pow {f : F} {D : Dv k F} (hf : IsUnitOnSupport f D) (n : ℕ) : ev (f ^ n) D = ev f D ^ n := by
  rw [← zpow_natCast, ev_zpow hf, zpow_natCast]

theorem ev_inv {f : F} {D : Dv k F} (hf : IsUnitOnSupport f D) : ev f⁻¹ D = (ev f D)⁻¹ := by
  rw [← zpow_neg_one, ev_zpow hf, zpow_neg_one]

theorem ev_const {c : k} (hc : c ≠ 0) (D : Dv k F) : ev (algebraMap k F c) D = c ^ deg D := by
  rw [ev_eq _ (D := D) subset_rfl]
  simp only [val_const]
  unfold deg Finsupp.sum
  classical
  induction D.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]

end
end AbsoluteGrothendieck.PicTorsionPairing
