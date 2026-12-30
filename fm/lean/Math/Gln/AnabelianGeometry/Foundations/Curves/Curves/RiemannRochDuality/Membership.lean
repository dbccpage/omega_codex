import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs

universe u

namespace PadicSections
namespace K

open B

section Lemmas

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem place_valuation_add_le {V : HPlace k F} {f h : F} {b} (hf : V.1.valuation f ≤ b)
    (hh : V.1.valuation h ≤ b) : V.1.valuation (f + h) ≤ b :=
  (V.1.valuation.map_add f h).trans (max_le hf hh)

private theorem place_valuation_smul_le {V : HPlace k F} {f : F} {b} (c : k) (hf : V.1.valuation f ≤ b) :
    V.1.valuation (c • f) ≤ b := by
  rw [Algebra.smul_def, map_mul]
  have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  exact (mul_le_of_le_one_left' hc).trans hf

private def OffPointSubmodule (P0 : HPlace k F) (D : HDiv k F) : Submodule k F where
  carrier := {f | HasOrderBoundAwayFrom P0 D f}
  zero_mem' := fun V t _ _ => by simp
  add_mem' := fun hf hh V t hV ht => place_valuation_add_le (hf V t hV ht) (hh V t hV ht)
  smul_mem' := fun c _ hf V t hV ht => place_valuation_smul_le c (hf V t hV ht)

private def AtPointSubmodule (P0 : HPlace k F) (D : HDiv k F) : Submodule k F where
  carrier := {f | HasOrderBoundAt P0 D f}
  zero_mem' := fun t _ => by simp
  add_mem' := fun hf hh t ht => place_valuation_add_le (hf t ht) (hh t ht)
  smul_mem' := fun c _ hf t ht => place_valuation_smul_le c (hf t ht)

private def OrderConditionSubmodule (D : HDiv k F) : Submodule k F where
  carrier := {f | InL D f}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun hf hh V t ht => place_valuation_add_le (hf V t ht) (hh V t ht)
  smul_mem' := fun c _ hf V t ht => place_valuation_smul_le c (hf V t ht)

private theorem mem_orderBoundedAwaySubmodule_iff (P0 : HPlace k F) (D : HDiv k F) (f : F) :
    f ∈ OrderBoundedAwaySubmodule P0 D ↔ HasOrderBoundAwayFrom P0 D f := by
  have : OrderBoundedAwaySubmodule P0 D = OffPointSubmodule P0 D := Submodule.span_eq (OffPointSubmodule P0 D)
  rw [this]; rfl

private theorem mem_orderBoundedAtSubmodule_iff (P0 : HPlace k F) (D : HDiv k F) (f : F) :
    f ∈ OrderBoundedAtSubmodule P0 D ↔ HasOrderBoundAt P0 D f := by
  have : OrderBoundedAtSubmodule P0 D = AtPointSubmodule P0 D := Submodule.span_eq (AtPointSubmodule P0 D)
  rw [this]; rfl

private theorem mem_LSp_iff_inL₃ (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  have : LSp D = OrderConditionSubmodule D := Submodule.span_eq (OrderConditionSubmodule D)
  rw [this]; rfl

private theorem inL_iff_orderBoundAway_and_orderBoundAt (P0 : HPlace k F) (D : HDiv k F) (f : F) :
    InL D f ↔ HasOrderBoundAwayFrom P0 D f ∧ HasOrderBoundAt P0 D f := by
  constructor
  · intro h
    exact ⟨fun V t _ ht => h V t ht, fun t ht => h P0 t ht⟩
  · rintro ⟨hA, hO⟩ V t ht
    by_cases hV : V = P0
    · subst hV; exact hO t ht
    · exact hA V t hV ht

end Lemmas

theorem memOrderBoundedSubmodules_holds : MemOrderBoundedSubmodules.{u} := by
  intro k F _ _ _ P0 D
  refine ⟨mem_orderBoundedAwaySubmodule_iff P0 D, mem_orderBoundedAtSubmodule_iff P0 D, ?_⟩
  ext f
  rw [Submodule.mem_inf, mem_LSp_iff_inL₃, mem_orderBoundedAwaySubmodule_iff, mem_orderBoundedAtSubmodule_iff, inL_iff_orderBoundAway_and_orderBoundAt P0]

theorem mulMapsOrderBoundedSum_holds : MulMapsOrderBoundedSum.{u} := by
  intro k F _ _ _ P0 X E f x hf hx
  have hfL : InL E f := (mem_LSp_iff_inL₃ E f).1 hf
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hyA := (mem_orderBoundedAwaySubmodule_iff P0 X y).1 hy
  have hzO := (mem_orderBoundedAtSubmodule_iff P0 X z).1 hz
  rw [mul_add]
  refine Submodule.add_mem_sup ((mem_orderBoundedAwaySubmodule_iff P0 (X + E) _).2 ?_)
    ((mem_orderBoundedAtSubmodule_iff P0 (X + E) _).2 ?_)
  · intro V t hV ht
    rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht), mul_comm]
    exact mul_le_mul' (hyA V t hV ht) (hfL V t ht)
  · intro t ht
    rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero P0 ht), mul_comm]
    exact mul_le_mul' (hzO t ht) (hfL P0 t ht)

end K
end PadicSections
