import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.RingModuloDivisor
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.CongruenceSubgroups

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem famI_mul (x y : Ide ka K) : ideleComponentFamily (x * y) = ideleComponentFamily x * ideleComponentFamily y := by
  funext v; simp [ideleComponentFamily]

theorem famI_one : ideleComponentFamily (1 : Ide ka K) = 1 := by
  funext v; simp [ideleComponentFamily]

theorem int_of_allU {x : Ide ka K} (h : IsUnitAtAllPlaces x) (f : B.HDiv ka K) : isIntegralOnSupport f (ideleComponentFamily x) :=
  fun w _ => (w.1.valuation_le_one_iff _).1 (le_of_eq (h w))

theorem forall_unit_of_unitIdelesOneModDivisor_zero {x : UnitIdelesOneModDivisor (0 : B.HDiv ka K)} : IsUnitAtAllPlaces x.1 := (mem_UD_iff.1 x.2).1

theorem isIntegralOnSupport_one (f : B.HDiv ka K) : isIntegralOnSupport f (1 : B.HPlace ka K → K) := fun w _ => w.1.one_mem

def unitIdeleReduction (f : B.HDiv ka K) : UnitIdelesOneModDivisor (0 : B.HDiv ka K) →* (divisorQuotientRing f)ˣ where
  toFun x := ⟨reduceModDivisor f (ideleComponentFamily x.1), reduceModDivisor f (ideleComponentFamily (x⁻¹).1),
    by rw [← reduceModDivisor_mul (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f) (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f),
      ← famI_mul, Subgroup.coe_inv, mul_inv_cancel, famI_one, reduceModDivisor_one],
    by rw [← reduceModDivisor_mul (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f) (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f),
      ← famI_mul, Subgroup.coe_inv, inv_mul_cancel, famI_one, reduceModDivisor_one]⟩
  map_one' := by
    ext1
    simp only [OneMemClass.coe_one, famI_one, reduceModDivisor_one, Units.val_one]
  map_mul' x y := by
    ext1
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [famI_mul, reduceModDivisor_mul (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f) (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f)]

theorem unitIdeleReduction_val₂ (f : B.HDiv ka K) (x : UnitIdelesOneModDivisor (0 : B.HDiv ka K)) :
    ((unitIdeleReduction f x : (divisorQuotientRing f)ˣ) : divisorQuotientRing f) = reduceModDivisor f (ideleComponentFamily x.1) := rfl

theorem og_zero_of_mem {v : B.HPlace ka K} {x : K} (hx : x ∈ v.1) : Og v x 0 := by
  intro t _
  rw [zpow_zero]
  exact (v.1.valuation_le_one_iff _).2 hx

theorem ker_unitIdeleReduction {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) :
    (unitIdeleReduction f).ker = (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0) := by
  ext x
  rw [MonoidHom.mem_ker, Units.ext_iff, unitIdeleReduction_val₂, Units.val_one, ← reduceModDivisor_one f,
    reduceModDivisor_eq_iff hf hu (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f) (isIntegralOnSupport_one f), Subgroup.mem_subgroupOf,
    mem_UD_iff]
  constructor
  · intro h
    refine ⟨forall_unit_of_unitIdelesOneModDivisor_zero, fun v => ?_⟩
    by_cases hv : v ∈ f.support
    · simpa using h v hv
    · rw [Finsupp.notMem_support_iff.1 hv]
      exact og_zero_of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (le_of_eq (forall_unit_of_unitIdelesOneModDivisor_zero (x := x) v))) v.1.one_mem)
  · rintro ⟨-, h⟩ w _
    simpa using h w


theorem unitIdeleReduction_surjective {f : B.HDiv ka K} (hf : 0 ≤ f) : Function.Surjective (unitIdeleReduction f) := by
  intro r
  set a := liftModDivisor f (r : divisorQuotientRing f) with ha
  have hunit : ∀ w (h : w ∈ f.support), w.1.valuation (a w) = 1 := by
    intro w h
    have hr : IsUnit ((r : divisorQuotientRing f) ⟨w, h⟩) := r.isUnit.map (Pi.evalMonoidHom (fun i : f.support => localQuotientRing f i.1) ⟨w, h⟩)
    rw [← (Ideal.Quotient.mk_surjective ((r : divisorQuotientRing f) ⟨w, h⟩)).choose_spec] at hr
    have h1 : 1 ≤ (f w).toNat := by
      have h2 := hf w; have h3 := Finsupp.mem_support_iff.1 h
      rw [Finsupp.zero_apply] at h2; omega
    have hu := isUnit_of_isUnit_mk_maximalIdeal_pow h1 _ hr
    have := valuation_eq_one_of_isUnit_place _ hu
    rw [ha]; unfold liftModDivisor; rw [dif_pos h]; exact this
  have hne : ∀ w (h : w ∈ f.support), a w ≠ 0 := by
    intro w h h0; have := hunit w h; rw [h0, map_zero] at this; exact zero_ne_one this
  let x0 : Ide ka K := ⟨fun w => if h : w ∈ f.support then Units.mk0 (a w) (hne w h) else 1, by
    apply Set.finite_empty.subset
    intro v hv
    apply hv
    by_cases h : v ∈ f.support
    · simp [h, hunit v h]
    · simp [h]⟩
  have hx0 : ∀ v : B.HPlace ka K, v.1.valuation (ideleComponentFamily x0 v) = 1 := by
    intro v; by_cases h : v ∈ f.support
    · simp [x0, ideleComponentFamily, h, hunit v h]
    · simp [x0, ideleComponentFamily, h]
  have hmem : x0 ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := by
    refine mem_UD_iff.2 ⟨fun v => hx0 v, fun v => ?_⟩
    rw [Finsupp.zero_apply]
    exact og_zero_of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (le_of_eq (hx0 v))) v.1.one_mem)
  refine ⟨⟨x0, hmem⟩, Units.ext ?_⟩
  rw [unitIdeleReduction_val₂, reduceModDivisor_congr (b := a) (fun w hw => by simp [ideleComponentFamily, x0, hw])]
  exact reduceModDivisor_liftModDivisor f _

theorem finite_divisorQuotientRing (f : B.HDiv ka K) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w)) : Finite (divisorQuotientRing f) := by
  have : ∀ w : f.support, Finite (localQuotientRing f w.1) := fun w => by
    obtain ⟨t, ht⟩ := hu w.1; exact finite_quotient_maximalIdeal_pow₃ ht _ (hres w.1)
  infer_instance

theorem card_divisorQuotientRing_eq_prod (f : B.HDiv ka K) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) :
    Nat.card (divisorQuotientRing f) = ∏ w : f.support, Nat.card (PlaceResidueField ka K w.1) ^ (f w.1).toNat := by
  rw [Nat.card_pi]
  congr 1
  funext w
  obtain ⟨t, ht⟩ := hu w.1
  exact card_quotient_maximalIdeal_pow ht _

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
