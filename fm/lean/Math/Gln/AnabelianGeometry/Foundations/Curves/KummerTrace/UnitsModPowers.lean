import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def UnitsDivisorDivisibleOff (Sf : Finset (HPlace k F)) (n : ℕ) : Subgroup Fˣ where
  carrier := twUSet k F (Sf : Set (HPlace k F)) n
  one_mem' := ⟨0, by simpa using (isDivOf_one₂ (k := k) (F := F)), fun V _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨D, hD, hDn⟩ ⟨E, hE, hEn⟩
    refine ⟨D + E, ?_, fun V hV => ?_⟩
    · rw [Units.val_mul]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul hD hE
    · rw [Finsupp.add_apply]; exact dvd_add (hDn V hV) (hEn V hV)
  inv_mem' := by
    rintro f ⟨D, hD, hDn⟩
    refine ⟨-D, ?_, fun V hV => ?_⟩
    · rw [Units.val_inv_eq_inv_val]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_inv hD
    · rw [Finsupp.neg_apply]; exact (hDn V hV).neg_right

abbrev PowersInDivisibleUnits (Sf : Finset (HPlace k F)) (n : ℕ) : Subgroup (UnitsDivisorDivisibleOff Sf n) := (twPow F n).subgroupOf (UnitsDivisorDivisibleOff Sf n)

abbrev Xq (Sf : Finset (HPlace k F)) (n : ℕ) : Type := Additive (UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n)

theorem Xq_nsmul_eq_zero (Sf : Finset (HPlace k F)) (n : ℕ) (x : Xq Sf n) : n • x = 0 := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    show Additive.ofMul (((f ^ n : UnitsDivisorDivisibleOff Sf n) : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n)) = Additive.ofMul 1
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨(f : Fˣ), rfl⟩

instance (Sf : Finset (HPlace k F)) (n : ℕ) : Module (ZMod n) (Xq Sf n) :=
  AddCommGroup.zmodModule (Xq_nsmul_eq_zero Sf n)

def dv (Sf : Finset (HPlace k F)) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) : HDiv k F := Classical.choose f.2

theorem isDivOf_unitDivisor_and_dvd (Sf : Finset (HPlace k F)) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) :
    IsDivOf k F ((f : Fˣ) : F) (dv Sf n f) ∧ ∀ V, V ∉ (Sf : Set (HPlace k F)) → (n : ℤ) ∣ dv Sf n f V :=
  Classical.choose_spec f.2

theorem unitDivisor_eq_of_isDivOf (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {Sf : Finset (HPlace k F)} {n : ℕ}
    (f : UnitsDivisorDivisibleOff Sf n) {D : HDiv k F} (hD : IsDivOf k F ((f : Fˣ) : F) D) : dv Sf n f = D :=
  PadicSections.K.HyperellipticPrincipalDivisors.div_unique hex (isDivOf_unitDivisor_and_dvd Sf n f).1 hD

def rU (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (Sf : Finset (HPlace k F)) (n : ℕ) :
    UnitsDivisorDivisibleOff Sf n →* Multiplicative (Sf → ZMod n) where
  toFun f := Multiplicative.ofAdd fun V => ((dv Sf n f (V : HPlace k F) : ℤ) : ZMod n)
  map_one' := by
    have : dv Sf n 1 = 0 := unitDivisor_eq_of_isDivOf hex 1 (by simpa using (isDivOf_one₂ (k := k) (F := F)))
    simp [this]
    rfl
  map_mul' f g := by
    have h1 : IsDivOf k F (((f * g : UnitsDivisorDivisibleOff Sf n) : Fˣ) : F) (dv Sf n f + dv Sf n g) := by
      rw [Subgroup.coe_mul, Units.val_mul]
      exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul (isDivOf_unitDivisor_and_dvd Sf n f).1 (isDivOf_unitDivisor_and_dvd Sf n g).1
    have : dv Sf n (f * g) = dv Sf n f + dv Sf n g := unitDivisor_eq_of_isDivOf hex (f * g) h1
    apply Multiplicative.toAdd.injective
    funext V
    simp [this]

theorem rU_eq_one_of_mem_Pw (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed k] (hF : IsFunField k F)
    (Sf : Finset (HPlace k F)) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) (hf : f ∈ PowersInDivisibleUnits Sf n) :
    rU (hB k F hF).2.1 Sf n f = 1 := by
  rw [Subgroup.mem_subgroupOf] at hf
  obtain ⟨h, hh⟩ := hf
  obtain ⟨E, hE⟩ := (hB k F hF).2.2.1 (h : F) h.ne_zero
  have hd : dv Sf n f = n • E := unitDivisor_eq_of_isDivOf (hB k F hF).2.1 f (by
    rw [← hh]
    simpa using isDivOf_pow_nsmul₇ hE n)
  apply Multiplicative.toAdd.injective
  funext V
  simp [rU, hd]

def ordersOnPowerQuotient (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed k] (hF : IsFunField k F)
    (Sf : Finset (HPlace k F)) (n : ℕ) : Xq Sf n →+ (Sf → ZMod n) :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (PowersInDivisibleUnits Sf n) (rU (hB k F hF).2.1 Sf n)
    (fun f hf => rU_eq_one_of_mem_Pw hB hF Sf n f hf))

theorem rQ_mk_apply_eq_dv (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed k] (hF : IsFunField k F)
    (Sf : Finset (HPlace k F)) (n : ℕ) (f : UnitsDivisorDivisibleOff Sf n) (V : Sf) :
    ordersOnPowerQuotient hB hF Sf n (Additive.ofMul (f : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n)) V = ((dv Sf n f V : ℤ) : ZMod n) := rfl

end SUnitsModPowers
end G
end PadicSections
