import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.OrderAndResidue
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteDimension

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace SUnitFiniteGeneration

open B CapD

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def usub (S : Set (ValuationSubring K)) : Subgroup Kˣ where
  carrier := {z | SUnit (ka := ka) S (z : K)}
  one_mem' := ⟨one_ne_zero, fun V _ _ => ⟨V.one_mem, by simpa using V.one_mem⟩⟩
  mul_mem' := fun {a b} ha hb => ⟨(a * b).ne_zero, fun V hV hS => by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact V.mul_mem _ _ (ha.2 V hV hS).1 (hb.2 V hV hS).1
    · rw [Units.val_mul, mul_inv]; exact V.mul_mem _ _ (ha.2 V hV hS).2 (hb.2 V hV hS).2⟩
  inv_mem' := fun {a} ha => ⟨a⁻¹.ne_zero, fun V hV hS => by
    rw [Units.val_inv_eq_inv_val, inv_inv]
    exact ⟨(ha.2 V hV hS).2, (ha.2 V hV hS).1⟩⟩

theorem mem_usub {S : Set (ValuationSubring K)} {z : Kˣ} :
    z ∈ usub (ka := ka) S ↔ SUnit (ka := ka) S (z : K) := Iff.rfl

theorem unif_ex (hF : IsFunField ka K) (P : HPlace ka K) : ∃ t : K, IsUnif P t := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF P
  exact ⟨t, ht⟩

theorem ord_mul (hF : IsFunField ka K) (P : HPlace ka K) (a b : Kˣ) :
    PlaceOrderResidue.placeOrder₄ hF P (a * b) = PlaceOrderResidue.placeOrder₄ hF P a + PlaceOrderResidue.placeOrder₄ hF P b := by
  obtain ⟨t, ht⟩ := unif_ex hF P
  exact PlaceOrderResidue.placeOrder_mul hF P a b ht

theorem ord_one (hF : IsFunField ka K) (P : HPlace ka K) : PlaceOrderResidue.placeOrder₄ hF P 1 = 0 := by
  obtain ⟨t, ht⟩ := unif_ex hF P
  exact PlaceOrderResidue.placeOrder_eq_of_valuation_eq hF P 1 ht 0 (by simp)

theorem ord_inv (hF : IsFunField ka K) (P : HPlace ka K) (a : Kˣ) :
    PlaceOrderResidue.placeOrder₄ hF P a⁻¹ = - PlaceOrderResidue.placeOrder₄ hF P a := by
  have h := ord_mul hF P a a⁻¹
  rw [mul_inv_cancel, ord_one] at h
  omega

theorem val_of_ord (hF : IsFunField ka K) (P : HPlace ka K) (a : Kˣ)
    (h : PlaceOrderResidue.placeOrder₄ hF P a = 0) : P.1.valuation (a : K) = 1 := by
  obtain ⟨t, ht⟩ := unif_ex hF P
  rw [PlaceOrderResidue.valuation_eq_zpow_placeOrder hF P a ht, h, zpow_zero]


theorem ker_const (hF : IsFunField ka K) {S : Set (ValuationSubring K)} {z : Kˣ}
    (hz : z ∈ usub (ka := ka) S)
    (h0 : ∀ P : HPlace ka K, P.1 ∈ S → PlaceOrderResidue.placeOrder₄ hF P z = 0) :
    ∃ c : ka, algebraMap ka K c = (z : K) := by
  by_cases ha : IsAlgebraic ka (z : K)
  · exact hF.2.2 _ ha
  · exfalso
    obtain ⟨V, hV⟩ := PadicSections.H.exists_zero_of_transcendental (E := ka) (FE := K) ha
    by_cases hVS : V.1 ∈ S
    · rw [val_of_ord hF V z (h0 V hVS)] at hV
      exact lt_irrefl _ hV
    · have hi : ((z : K))⁻¹ ∈ V.1 := (hz.2 V.1 ⟨V.2.2, V.2.1⟩ hVS).2
      have h2 : V.1.valuation ((z : K))⁻¹ ≤ 1 := (V.1.valuation_le_one_iff _).2 hi
      have h3 : V.1.valuation ((z : K) * (z : K)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ z.ne_zero, map_one]
      rw [map_mul] at h3
      have h4 : V.1.valuation (z : K) * V.1.valuation ((z : K))⁻¹ ≤ V.1.valuation (z : K) * 1 :=
        by gcongr
      rw [h3, mul_one] at h4
      exact lt_irrefl _ (lt_of_le_of_lt h4 hV)

theorem const_mem {S : Set (ValuationSubring K)} (c : kaˣ) :
    Units.map (algebraMap ka K : ka →* K) c ∈ usub (ka := ka) S := by
  refine ⟨Units.ne_zero _, fun V hV _ => ⟨?_, ?_⟩⟩
  · exact hV.2 _
  · have : ((Units.map (algebraMap ka K : ka →* K) c : Kˣ) : K)⁻¹ = algebraMap ka K (c : ka)⁻¹ := by
      simp [map_inv₀]
    rw [this]; exact hV.2 _


def ordersAtPlaces (hF : IsFunField ka K) (T : Set (HPlace ka K)) (z : Kˣ) : T → ℤ :=
  fun P => PlaceOrderResidue.placeOrder₄ hF P.1 z

theorem ordersAtPlaces_mul (hF : IsFunField ka K) (T : Set (HPlace ka K)) (a b : Kˣ) :
    ordersAtPlaces hF T (a * b) = ordersAtPlaces hF T a + ordersAtPlaces hF T b := funext fun P => ord_mul hF P.1 a b

theorem ordersAtPlaces_one (hF : IsFunField ka K) (T : Set (HPlace ka K)) : ordersAtPlaces hF T 1 = 0 :=
  funext fun P => ord_one hF P.1

theorem ordersAtPlaces_inv (hF : IsFunField ka K) (T : Set (HPlace ka K)) (a : Kˣ) :
    ordersAtPlaces hF T a⁻¹ = - ordersAtPlaces hF T a := funext fun P => ord_inv hF P.1 a

def imA (hF : IsFunField ka K) (S : Set (ValuationSubring K)) (T : Set (HPlace ka K)) :
    AddSubgroup (T → ℤ) where
  carrier := {f | ∃ z ∈ usub (ka := ka) S, ordersAtPlaces hF T z = f}
  zero_mem' := ⟨1, (usub S).one_mem, ordersAtPlaces_one hF T⟩
  add_mem' := fun {f g} hf hg => by
    obtain ⟨a, ha, rfl⟩ := hf
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨a * b, (usub S).mul_mem ha hb, ordersAtPlaces_mul hF T a b⟩
  neg_mem' := fun {f} hf => by
    obtain ⟨a, ha, rfl⟩ := hf
    exact ⟨a⁻¹, (usub S).inv_mem ha, ordersAtPlaces_inv hF T a⟩

theorem main_ex (hF : IsFunField ka K) [Finite ka] (S : Set (ValuationSubring K)) (hS : S.Finite) :
    ∃ gen : Finset Kˣ, (∀ z ∈ gen, SUnit (ka := ka) S (z : K)) ∧
      ∀ z : Kˣ, SUnit (ka := ka) S (z : K) → z ∈ Subgroup.closure (gen : Set Kˣ) := by
  let T : Set (HPlace ka K) := {P | P.1 ∈ S}
  have hT : T.Finite := hS.preimage (fun a _ b _ h => Subtype.ext h)
  have : Finite T := hT.to_subtype
  let A := imA (ka := ka) hF S T
  have hfg : (AddSubgroup.toIntSubmodule A).FG := IsNoetherian.noetherian _
  obtain ⟨G', hG'⟩ := hfg
  have hmem : ∀ g ∈ (G' : Set (T → ℤ)), ∃ z, z ∈ usub (ka := ka) S ∧ ordersAtPlaces hF T z = g := by
    intro g hg
    have h1 : g ∈ AddSubgroup.toIntSubmodule A := hG' ▸ Submodule.subset_span hg
    exact h1
  choose! pre hpre using hmem
  let C : Set Kˣ := Set.range (Units.map (algebraMap ka K : ka →* K))
  have hC : C.Finite := Set.finite_range _
  refine ⟨G'.image pre ∪ hC.toFinset, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset] at hz
    rcases hz with ⟨g, hg, rfl⟩ | ⟨c, rfl⟩
    · exact (hpre g hg).1
    · exact const_mem c
  · intro z hz
    have hzA : ordersAtPlaces hF T z ∈ (Submodule.span ℤ (G' : Set (T → ℤ))).toAddSubgroup := by
      rw [hG']; exact ⟨z, hz, rfl⟩
    rw [Submodule.span_int_eq_addSubgroupClosure] at hzA
    have key : ∀ f ∈ AddSubgroup.closure (G' : Set (T → ℤ)),
        ∃ w ∈ Subgroup.closure (pre '' (G' : Set (T → ℤ))), ordersAtPlaces hF T w = f := by
      intro f hf
      induction hf using AddSubgroup.closure_induction with
      | mem g hg => exact ⟨pre g, Subgroup.subset_closure ⟨g, hg, rfl⟩, (hpre g hg).2⟩
      | zero => exact ⟨1, Subgroup.one_mem _, ordersAtPlaces_one hF T⟩
      | add f g _ _ hf hg =>
        obtain ⟨a, ha, rfl⟩ := hf
        obtain ⟨b, hb, rfl⟩ := hg
        exact ⟨a * b, Subgroup.mul_mem _ ha hb, ordersAtPlaces_mul hF T a b⟩
      | neg f _ hf =>
        obtain ⟨a, ha, rfl⟩ := hf
        exact ⟨a⁻¹, Subgroup.inv_mem _ ha, ordersAtPlaces_inv hF T a⟩
    obtain ⟨w, hw, hwz⟩ := key _ hzA
    have hwU : w ∈ usub (ka := ka) S := (Subgroup.closure_le _).2
      (by rintro _ ⟨g, hg, rfl⟩; exact (hpre g hg).1) hw
    have hq : w⁻¹ * z ∈ usub (ka := ka) S := (usub S).mul_mem ((usub S).inv_mem hwU) hz
    have hq0 : ∀ P : HPlace ka K, P.1 ∈ S → PlaceOrderResidue.placeOrder₄ hF P (w⁻¹ * z) = 0 := by
      intro P hP
      have h1 := congrFun hwz ⟨P, hP⟩
      simp only [ordersAtPlaces] at h1
      rw [ord_mul, ord_inv, h1]; ring
    obtain ⟨c, hc⟩ := ker_const hF hq hq0
    have hc0 : c ≠ 0 := by
      rintro rfl; exact (w⁻¹ * z).ne_zero (by rw [← hc, map_zero])
    have hqC : w⁻¹ * z ∈ C := ⟨Units.mk0 c hc0, by ext; simp [hc]⟩
    have hsub : pre '' (G' : Set (T → ℤ)) ⊆ ((G'.image pre ∪ hC.toFinset : Finset Kˣ) : Set Kˣ) := by
      rw [Finset.coe_union, Finset.coe_image]; exact Set.subset_union_left
    have hqg : w⁻¹ * z ∈ ((G'.image pre ∪ hC.toFinset : Finset Kˣ) : Set Kˣ) := by
      rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Set.mem_union_right _ hqC
    have hz' : z = w * (w⁻¹ * z) := by group
    rw [hz']
    exact Subgroup.mul_mem _ (Subgroup.closure_mono hsub hw) (Subgroup.subset_closure hqg)

end SUnitFiniteGeneration

open CapD

theorem capUFg_holds : SUnitsFinitelyGenerated := by
  intro p ka K _ _ _ _ _ _ hK S hS
  exact SUnitFiniteGeneration.main_ex hK S hS

end G
end PadicSections
