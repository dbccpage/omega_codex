import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.UnitsModPowers

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem kummer_divisibleDivisorUnits_le (Sf : Finset (HPlace k F)) (n : ℕ) : divisibleDivisorUnits k F n ≤ UnitsDivisorDivisibleOff Sf n := by
  rintro f ⟨E, hE⟩
  refine ⟨n • E, hE, fun V _ => ?_⟩
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

def unitsModPowersInclusion (Sf : Finset (HPlace k F)) (n : ℕ) :
    divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n) →* UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n :=
  QuotientGroup.map _ _ (Subgroup.inclusion (kummer_divisibleDivisorUnits_le Sf n)) (by
    intro f hf
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf] at hf
    exact hf)

theorem unitsModPowersInclusion_mk (Sf : Finset (HPlace k F)) (n : ℕ) (f : divisibleDivisorUnits k F n) :
    unitsModPowersInclusion Sf n (f : divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n)) =
      ((Subgroup.inclusion (kummer_divisibleDivisorUnits_le Sf n) f : UnitsDivisorDivisibleOff Sf n) : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n) := rfl

theorem unitsModPowersInclusion_injective (Sf : Finset (HPlace k F)) (n : ℕ) : Function.Injective (unitsModPowersInclusion Sf n) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [MonoidHom.mem_ker, unitsModPowersInclusion_mk, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hx

variable [IsAlgClosed k]

def e1 (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (n : ℕ) (hn : 0 < n) :
    divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n) ≃* Multiplicative (Pic0Tors k F n) :=
  (QuotientGroup.quotientMulEquivOfEq (rootDivisorClassHom_ker hB hF hdeg hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (rootDivisorClassHom_surj (hB k F hF).2.1 hdeg hn))

theorem e1_mk (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (n : ℕ) (hn : 0 < n) (f : divisibleDivisorUnits k F n) :
    e1 hB hF hdeg n hn (f : divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n)) =
      rootDivisorClassHom (hB k F hF).2.1 hdeg hn f := rfl

def iQ (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (Sf : Finset (HPlace k F)) (n : ℕ) (hn : 0 < n) : Pic0Tors k F n →+ Xq Sf n :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (unitsModPowersInclusion Sf n ((e1 hB hF hdeg n hn).symm
    (Multiplicative.ofAdd x)))) (fun a b => by
      simp only [ofAdd_add, map_mul]
      rfl)

theorem picardTorsionToUnitsModPowers_injective (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (Sf : Finset (HPlace k F)) (n : ℕ) (hn : 0 < n) : Function.Injective (iQ hB hF hdeg Sf n hn) := by
  intro a b h
  have h1 := unitsModPowersInclusion_injective Sf n (Additive.ofMul.injective h)
  exact Multiplicative.ofAdd.injective ((e1 hB hF hdeg n hn).symm.injective h1)

theorem exact_mid (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F)
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (Sf : Finset (HPlace k F)) (n : ℕ) (hn : 0 < n)
    (y : Xq Sf n) : ordersOnPowerQuotient hB hF Sf n y = 0 ↔ ∃ x, iQ hB hF hdeg Sf n hn x = y := by
  have hex := (hB k F hF).2.1
  constructor
  · intro hy
    induction y using QuotientGroup.induction_on with
    | H f =>
      have hS : ∀ V : Sf, (n : ℤ) ∣ dv Sf n f V := fun V => by
        have := congrFun hy V
        change ((dv Sf n f V : ℤ) : ZMod n) = 0 at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
      have hall : ∀ V, (n : ℤ) ∣ dv Sf n f V := fun V => by
        by_cases hV : V ∈ Sf
        · exact hS ⟨V, hV⟩
        · exact (isDivOf_unitDivisor_and_dvd Sf n f).2 V (by simpa using hV)
      set D := dv Sf n f
      let E : HDiv k F := Finsupp.mapRange (fun z : ℤ => z / n) (by simp) D
      have hE : n • E = D := by
        ext V
        simp only [E, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
        exact Int.mul_ediv_cancel' (hall V)
      have hf : (f : Fˣ) ∈ divisibleDivisorUnits k F n := ⟨E, by rw [hE]; exact (isDivOf_unitDivisor_and_dvd Sf n f).1⟩
      refine ⟨Multiplicative.toAdd (e1 hB hF hdeg n hn
        ((⟨(f : Fˣ), hf⟩ : divisibleDivisorUnits k F n) : divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n))), ?_⟩
      show Additive.ofMul (unitsModPowersInclusion Sf n ((e1 hB hF hdeg n hn).symm _)) = _
      rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, unitsModPowersInclusion_mk]
      rfl
  · rintro ⟨x, rfl⟩
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective ((e1 hB hF hdeg n hn).symm (Multiplicative.ofAdd x))
    show ordersOnPowerQuotient hB hF Sf n (Additive.ofMul (unitsModPowersInclusion Sf n ((e1 hB hF hdeg n hn).symm _))) = 0
    rw [← hf, unitsModPowersInclusion_mk]
    funext V
    show ((dv Sf n (Subgroup.inclusion (kummer_divisibleDivisorUnits_le Sf n) f) V : ℤ) : ZMod n) = 0
    obtain ⟨E, hE⟩ := f.2
    have : dv Sf n (Subgroup.inclusion (kummer_divisibleDivisorUnits_le Sf n) f) = n • E := unitDivisor_eq_of_isDivOf hex _ hE
    rw [this, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    simp

end SUnitsModPowers
end G
end PadicSections
