import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Characters

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def negOneIdele : Ide ka K := ⟨fun _ => -1, Set.finite_empty.subset fun v hv => hv (by simp)⟩

theorem negOneIdele_mem_unitIdelesOneModDivisor_zero : (negOneIdele : Ide ka K) ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := by
  refine mem_UD_iff.2 ⟨fun v => by simp [negOneIdele], fun v => ?_⟩
  rw [Finsupp.zero_apply]
  have h : ideleComponentFamily (negOneIdele : Ide ka K) v = -1 := rfl
  rw [h]
  exact og_zero_of_mem (sub_mem (neg_mem v.1.one_mem) v.1.one_mem)

theorem unitIdeleReduction_negOneIdele (f : B.HDiv ka K) : unitIdeleReduction f ⟨negOneIdele, negOneIdele_mem_unitIdelesOneModDivisor_zero⟩ = -1 := by
  ext1
  rw [unitIdeleReduction_val₂, Units.val_neg, Units.val_one]
  funext w
  have h : ideleComponentFamily (negOneIdele : Ide ka K) w.1 = -1 := rfl
  simp only [reduceModDivisor, h, Pi.neg_apply, Pi.one_apply]
  rw [dif_pos (neg_mem w.1.1.one_mem)]
  have e : (⟨-1, neg_mem w.1.1.one_mem⟩ : ↥w.1.1) = -1 := rfl
  rw [e, map_neg, map_one]

theorem divisorQuotientUnitChar_neg_one {Rm : Type} [CommMonoid Rm] {f : B.HDiv ka K} (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {ch : Ide ka K →* Rmˣ} (hP : PrD f ch) : divisorQuotientUnitChar hP.1.1 hu ch hP.1.2.2.2 (-1) = 1 := by
  rw [← unitIdeleReduction_negOneIdele f, divisorQuotientUnitChar_U]
  exact hP.1.2.2.1 _ ⟨-1, fun v => rfl⟩

theorem exists_unitChar_ne_one_of_not_isUnit {Rm : Type} [CommMonoid Rm] {f : B.HDiv ka K} (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {ch : Ide ka K →* Rmˣ} (hP : PrD f ch) :
    ∀ y : divisorQuotientRing f, ¬ IsUnit y → ∃ h : (divisorQuotientRing f)ˣ, divisorQuotientUnitChar hP.1.1 hu ch hP.1.2.2.2 h ≠ 1 ∧ y * h = y := by
  intro y hy
  have hf := hP.1.1
  obtain ⟨w, hw⟩ : ∃ w : f.support, ¬ IsUnit (y w) := by
    by_contra h; push_neg at h; exact hy (Pi.isUnit_iff.2 h)
  obtain ⟨t, ht⟩ := hu w.1
  set yl := liftModDivisor f y with hyldef
  have hyi := isIntegralOnSupport_liftModDivisor f y
  have hyl : ¬ IsUnit (⟨yl w.1, hyi w.1 w.2⟩ : ↥w.1.1) := by
    intro hu'; apply hw
    have e : y w = Ideal.Quotient.mk _ ⟨yl w.1, hyi w.1 w.2⟩ := by
      have := congr_fun (reduceModDivisor_liftModDivisor f y) w
      rw [← this]; simp only [reduceModDivisor, dif_pos (hyi w.1 w.2)]; rfl
    rw [e]; exact hu'.map _
  have hylv : w.1.1.valuation (yl w.1) ≤ w.1.1.valuation t :=
    (mem_maximalIdeal_iff_valuation_le_uniformizer ht _).1 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hyl))
  have hfw : 1 ≤ f w.1 := by
    have h2 := hf w.1; have h3 := Finsupp.mem_support_iff.1 w.2
    rw [Finsupp.zero_apply] at h2; omega
  set f' := f - Finsupp.single w.1 1 with hf'
  have hf'v : ∀ v, f' v = if v = w.1 then f w.1 - 1 else f v := by
    intro v; rw [hf', Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : w.1 = v
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), sub_zero]
  obtain ⟨x, hxU, hx⟩ : ∃ x ∈ UnitIdelesOneModDivisor f', ch x ≠ 1 := by
    by_contra h; push_neg at h
    have h0 : 0 ≤ f' := fun v => by
      have h2 := hf v; rw [Finsupp.zero_apply] at h2 ⊢; rw [hf'v v]; split_ifs <;> omega
    have hle := hP.2 f' ⟨h0, hP.1.2.1, hP.1.2.2.1, h⟩ w.1
    rw [hf'v w.1, if_pos rfl] at hle; omega
  obtain ⟨hxa, hxo⟩ := mem_UD_iff.1 hxU
  have hx0 : x ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := mem_UD_iff.2 ⟨hxa, fun v => by
    rw [Finsupp.zero_apply]
    exact og_zero_of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (le_of_eq (hxa v))) v.1.one_mem)⟩
  refine ⟨unitIdeleReduction f ⟨x, hx0⟩, by rw [divisorQuotientUnitChar_U]; exact hx, ?_⟩
  rw [unitIdeleReduction_val₂, ← reduceModDivisor_liftModDivisor f y, ← reduceModDivisor_mul hyi (int_of_allU hxa f)]
  refine (reduceModDivisor_eq_iff hf hu (isIntegralOnSupport_mul hyi (int_of_allU hxa f)) hyi).2 fun u hu' => ?_
  have e : (yl * ideleComponentFamily x) u - yl u = yl u * (ideleComponentFamily x u - 1) := by simp only [Pi.mul_apply]; ring
  rw [e]
  by_cases huw : u = w.1
  · subst huw
    rw [og_iff_valuation_le ht]
    have h1 := (og_iff_valuation_le ht _ _).1 (hxo w.1)
    rw [hf'v w.1, if_pos rfl] at h1
    rw [map_mul]
    calc w.1.1.valuation (yl w.1) * w.1.1.valuation (ideleComponentFamily x w.1 - 1)
        ≤ w.1.1.valuation t * w.1.1.valuation t ^ (f w.1 - 1) := mul_le_mul' hylv h1
      _ = w.1.1.valuation t ^ (f w.1) := by
          rw [← zpow_one_add₀ (B.Voc_unif_ne_zero _ ht)]; congr 1; ring
  · have h1 := hxo u
    rw [hf'v u, if_neg huw] at h1
    exact og_mul_of_valuation_le_one h1 ((u.1.valuation_le_one_iff _).2 (hyi u hu'))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
