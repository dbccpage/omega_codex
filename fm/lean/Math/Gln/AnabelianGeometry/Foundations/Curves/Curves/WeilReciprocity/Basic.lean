import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs

universe u

namespace PadicSections
namespace K

open B V

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def LinearSystemSubmodule (X : HDiv k F) : Submodule k F where
  carrier := {f | InL X f}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {f g} hf hg V t ht =>
    (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))
  smul_mem' := fun c f hf V t ht => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hf V t ht)

theorem mem_riemannRochSpace_iff_inL₇ (X : HDiv k F) (a : F) : a ∈ LSp X ↔ InL X a := by
  have h : LSp X = LinearSystemSubmodule X := Submodule.span_eq (LinearSystemSubmodule X)
  rw [h]
  rfl

theorem inL_add_divisor_mul (X Y : HDiv k F) (a b : F) (ha : InL X a) (hb : InL Y b) :
    InL (X + Y) (a * b) := by
  intro V t ht
  have h0 := Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
  exact mul_le_mul' (ha V t ht) (hb V t ht)

theorem inL_sub_mul_iff_of_isDivOf (f : F) (E X : HDiv k F) (a : F) (hE : IsDivOf k F f E) :
    InL (X - E) (f * a) ↔ InL X a := by
  have key : ∀ (V : HPlace k F) (t : F), IsUnif V t →
      (V.1.valuation (f * a) ≤ V.1.valuation t ^ (-((X - E) V)) ↔
        V.1.valuation a ≤ V.1.valuation t ^ (-(X V))) := by
    intro V t ht
    have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    have e : V.1.valuation t ^ (-((X - E) V)) =
        V.1.valuation t ^ E V * V.1.valuation t ^ (-(X V)) := by
      rw [← zpow_add₀ ht0, Finsupp.sub_apply]; congr 1; ring
    rw [map_mul, hE V t ht, e]
    exact mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (zpow_ne_zero _ ht0))
  exact ⟨fun H V t ht => (key V t ht).1 (H V t ht), fun H V t ht => (key V t ht).2 (H V t ht)⟩

theorem inL_sub_single_sub_value (X : HDiv k F) (f : F) (P : HPlace k F) (c : k) (hX : 0 ≤ X)
    (hf : InL X f) (hP : X P = 0) (hv : IsValueAtPlace P f c) :
    InL (X - Finsupp.single P 1) (f - algebraMap k F c) := by
  intro V t ht
  by_cases hVP : V = P
  · subst hVP
    rw [Finsupp.sub_apply, hP, Finsupp.single_eq_same, zero_sub, neg_neg, zpow_one]
    exact ht.2 _ hv
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hVP, sub_zero]
    have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have h0 := Voc_unif_ne_zero V ht
    have h2 : (1 : _) ≤ V.1.valuation t ^ (-(X V)) :=
      one_le_zpow_of_nonpos₀ (pos_iff_ne_zero.2 h0) (le_of_lt ht.1) (neg_nonpos.2 (by simpa using hX V))
    exact (Valuation.map_sub _ _ _).trans (max_le (hf V t ht) (h1.trans h2))


theorem valueOnDivisor_of_exists_value_ne_zero {f : F} {X : HDiv k F}
    (hX : ∀ V ∈ X.support, ∃ c : k, IsValueAtPlace V f c ∧ c ≠ 0) :
    IsValueOnDivisor f X (ValueProdOnDivisor f X) :=
  ⟨fun V => UnitValueAtPlace V f, fun V hV => by
    obtain ⟨c, hc, hc0⟩ := hX V hV
    show IsValueAtPlace V f (UnitValueAtPlace V f) ∧ UnitValueAtPlace V f ≠ 0
    rw [unitValueAtPlace_eq_of_value hc hc0]
    exact ⟨hc, hc0⟩, rfl⟩

theorem exists_value_ne_zero_of_valueOnDivisor {f : F} {X : HDiv k F} {z : k} (h : IsValueOnDivisor f X z) :
    ∀ V ∈ X.support, ∃ c : k, IsValueAtPlace V f c ∧ c ≠ 0 := by
  obtain ⟨c, hc, -⟩ := h
  exact fun V hV => ⟨c V, hc V hV⟩

theorem valueOnDivisor_add {f : F} {D E : HDiv k F} {z w : k} (hD : IsValueOnDivisor f D z)
    (hE : IsValueOnDivisor f E w) : IsValueOnDivisor f (D + E) (z * w) := by
  classical
  rw [eq_valueProdOnDivisor_of_evalOnDivisor hD, eq_valueProdOnDivisor_of_evalOnDivisor hE, ← valueProdOnDivisor_add]
  apply valueOnDivisor_of_exists_value_ne_zero
  intro V hV
  rcases Finset.mem_union.1 (Finsupp.support_add hV) with h | h
  · exact exists_value_ne_zero_of_valueOnDivisor hD V h
  · exact exists_value_ne_zero_of_valueOnDivisor hE V h

theorem valueOnDivisor_neg {f : F} {D : HDiv k F} {z : k} (hD : IsValueOnDivisor f D z) :
    IsValueOnDivisor f (-D) z⁻¹ := by
  rw [eq_valueProdOnDivisor_of_evalOnDivisor hD, ← valueProdOnDivisor_neg]
  apply valueOnDivisor_of_exists_value_ne_zero
  intro V hV
  rw [Finsupp.support_neg] at hV
  exact exists_value_ne_zero_of_valueOnDivisor hD V hV

theorem valueOnDivisor_unique {f : F} {D : HDiv k F} {z w : k} (hz : IsValueOnDivisor f D z)
    (hw : IsValueOnDivisor f D w) : z = w := by
  rw [eq_valueProdOnDivisor_of_evalOnDivisor hz, eq_valueProdOnDivisor_of_evalOnDivisor hw]

theorem valueOnDivisor_list_sum_single (f : F) (ps : List (HPlace k F)) (c : HPlace k F → k)
    (h : ∀ P ∈ ps, IsValueAtPlace P f (c P) ∧ c P ≠ 0) :
    IsValueOnDivisor f (ps.map fun P => Finsupp.single P (1 : ℤ)).sum (ps.map c).prod := by
  induction ps with
  | nil =>
    refine ⟨fun _ => 1, fun V hV => by simp at hV, ?_⟩
    simp
  | cons P ps ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    apply valueOnDivisor_add _ (ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ))
    have hP := h P List.mem_cons_self
    refine ⟨c, fun V hV => ?_, ?_⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hV
      subst hV; exact hP
    · rw [Finsupp.prod_single_index (by simp), zpow_one]


theorem memRiemannRochSpaceIff_holds : MemRiemannRochSpaceIff.{u} := fun _ _ _ _ _ X a => mem_riemannRochSpace_iff_inL₇ X a

theorem linearSystem_mul : OrderConditionMul.{u} := fun _ _ _ _ _ X Y a b => inL_add_divisor_mul X Y a b

theorem linearSystem_shift : MulMapsRiemannRochSpaceOnto.{u} := fun _ _ _ _ _ f E X a => inL_sub_mul_iff_of_isDivOf f E X a

theorem linearSystem_sub_value : SubValueMemRiemannRochSpace.{u} :=
  fun _ _ _ _ _ X f P c => inL_sub_single_sub_value X f P c

theorem valueOnDivisorLaws_holds : ValueOnDivisorLaws.{u} := fun _ _ _ _ _ f =>
  ⟨fun _ _ _ _ => valueOnDivisor_add, fun _ _ => valueOnDivisor_neg, fun _ _ _ => valueOnDivisor_unique,
    fun ps c h => valueOnDivisor_list_sum_single f ps c h⟩

theorem exists_value_on_divisor_of_unit : ExistsValueOnDivisor.{0} := fun k F _ _ _ _ hF f D hD =>
  ⟨_, evalOnDivisor_valueProdOnDivisor (CBaseT_base k F hF).2.2.2.2.2.1 hD⟩

end K
end PadicSections
