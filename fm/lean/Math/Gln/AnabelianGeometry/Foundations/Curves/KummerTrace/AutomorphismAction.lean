import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.OrdersSumZero
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B PermutationTraceSumZero

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_push (s : ConstantPreservingAut₃ k F) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) :
    IsDivOf k F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

def Keeps (s : ConstantPreservingAut₃ k F) (Sf : Finset (HPlace k F)) : Prop := ∀ V, V ∈ Sf ↔ HPlace.push s V ∈ Sf

theorem push_apply' (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (V : HPlace k F) :
    HDiv.push s D V = D (HPlace.push s.inv V) := by
  conv_lhs => rw [← HPlace.push_inv s V]
  exact HDiv.push_apply s D _

def sUn (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (n : ℕ) : UnitsDivisorDivisibleOff Sf n →* UnitsDivisorDivisibleOff Sf n where
  toFun f := ⟨Units.map s.σ.toRingHom.toMonoidHom (f : Fˣ), by
    obtain ⟨D, hD, hDn⟩ := f.2
    refine ⟨HDiv.push s D, isDivOf_push s hD, fun V hV => ?_⟩
    rw [push_apply']
    apply hDn
    intro h
    apply hV
    have := (hK _).1 h
    rwa [HPlace.push_inv] at this⟩
  map_one' := by ext; simp
  map_mul' f g := by ext; simp

theorem sUn_val (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) :
    (((sUn s hK n f : UnitsDivisorDivisibleOff Sf n) : Fˣ) : F) = s.σ ((f : Fˣ) : F) := rfl

def sX (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (n : ℕ) : Xq Sf n →+ Xq Sf n :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ (sUn s hK n) (by
    intro f hf
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf] at hf
    obtain ⟨h, hh⟩ := hf
    refine ⟨Units.map s.σ.toRingHom.toMonoidHom h, ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.coe_map]
    rw [sUn_val, ← hh]
    simp))

theorem sX_mk_eq_mk_sUn (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) :
    sX s hK n (Additive.ofMul (f : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n)) =
      Additive.ofMul ((sUn s hK n f : UnitsDivisorDivisibleOff Sf n) : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n) := rfl

def piS (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) : Equiv.Perm Sf where
  toFun V := ⟨HPlace.push s.inv V, by
    rw [hK, HPlace.push_inv]; exact V.2⟩
  invFun V := ⟨HPlace.push s V, (hK _).1 V.2⟩
  left_inv V := Subtype.ext (HPlace.push_inv s V)
  right_inv V := Subtype.ext (HPlace.inv_push s V)

variable [IsAlgClosed k]

theorem rQ_sX_eq_funLeft (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (s : ConstantPreservingAut₃ k F)
    {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (n : ℕ) (y : Xq Sf n) :
    ordersOnPowerQuotient hB hF Sf n (sX s hK n y) = LinearMap.funLeft (ZMod n) (ZMod n) (piS s hK) (ordersOnPowerQuotient hB hF Sf n y) := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    funext V
    change ((dv Sf n (sUn s hK n f) V : ℤ) : ZMod n) = ((dv Sf n f (HPlace.push s.inv V) : ℤ) : ZMod n)
    rw [unitDivisor_eq_of_isDivOf (hB k F hF).2.1 (sUn s hK n f) (by rw [sUn_val]; exact isDivOf_push s (isDivOf_unitDivisor_and_dvd Sf n f).1),
      push_apply']

end SUnitsModPowers
end G
end PadicSections
