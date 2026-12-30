import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Values
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.CoefficientTransfer
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.CoprimeSplitting
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusExistence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem tameReciprocityClosure_of_parts (apply_eq_root_pow_mul : TameCharacterIsKummer) (hUnit : KummerRootUnitAfterScaling) (hUin : FrobeniusQuotientMemConstantExt)
    (hFin : ConstantExtensionPlacesOverFinite) (hLoc : TameCharacterFrobeniusValue) (hGlob : FrobeniusQuotientWeilReciprocity) : TameReciprocityClosure := by
  intro p hp ka K _ _ _ _ _ hK M et hop hin hord a D ha hD haM
  obtain ⟨n, hn0, hpn, hn⟩ := hord
  obtain ⟨ph, hph0⟩ := FrobeniusTowerRestriction.exists_frobenius_holds p ka K hp hK
  have hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka := fun c hc =>
    hph0 c (Subfield.subset_closure hc)
  refine reciprocity_frobenius_reduction hp hK et ph hph ha hD ?_
  intro g hg
  have hoff : ∀ x ∈ D.support, x ∉ M := fun x hx hxM =>
    (Finsupp.mem_support_iff.1 hx) (divisor_apply_eq_zero_of_valuation_sub_one_lt_one hK hD (haM x hxM))
  obtain ⟨y0, hy00, hy0n, hy0g⟩ := apply_eq_root_pow_mul p hp ka K hK et hop n hn0 hpn hn
  obtain ⟨b, hbL, hb0, hb⟩ := hUnit p hp ka K hK M et hin n hn0 hpn hn y0 hy00 hy0n hy0g
    D.support hoff
  set y := y0 * b with hydef
  have hy0 : y ≠ 0 := mul_ne_zero hy00 hb0
  have hyn : y ^ n ∈ constantExtensionSubfield p K := by
    rw [hydef, mul_pow]; exact Subfield.mul_mem _ hy0n (Subfield.pow_mem _ hbL n)
  have hyg : ∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y := by
    intro g' hg'
    rw [hydef, map_mul, hy0g g' hg', hg' b hbL, mul_assoc]
  have hyu : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∃ x ∈ D.support, below w = x.1) →
      w.valuation y = 1 := hb
  let u : constantExtensionSubfield p K := ⟨ph y / y ^ Nat.card ka,
    hUin p hp ka K hK et n hn0 hpn hn ph hph y hy0 hyn hyg⟩
  have hu : (u : Cl K) * y ^ Nat.card ka = ph y :=
    div_mul_cancel₀ _ (pow_ne_zero _ hy0)
  choose T hT using hFin p hp ka K hK
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  let c : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → ClosureConstantField (K := K) p := fun P =>
    if h : ∃ x, x ∈ D.support ∧ constantExtensionPlaceOver x P.1 then
      Classical.choose (valuation_frobenius_quotient hp hK ph y hy0 u hu h.choose
        (fun w hw hbw => hyu w hw ⟨h.choose, h.choose_spec.1, hbw⟩) P h.choose_spec.2)
    else 0
  have hc : ∀ x ∈ D.support, ∀ P ∈ T x, PadicSections.V.IsValueAtPlace P u (c P) := by
    intro x hx P hP
    have h : ∃ x, x ∈ D.support ∧ constantExtensionPlaceOver x P.1 := ⟨x, hx, (hT x P).1 hP⟩
    simp only [c, dif_pos h]
    exact Classical.choose_spec (valuation_frobenius_quotient hp hK ph y hy0 u hu h.choose
        (fun w hw hbw => hyu w hw ⟨h.choose, h.choose_spec.1, hbw⟩) P h.choose_spec.2)
  have hloc : ∀ x ∈ D.support,
      ((et (g x) : Cl K)) ^ Nat.card ka * ∏ P ∈ T x, (c P : Cl K) = 1 := fun x hx =>
    hLoc p hp ka K hK et n hn0 hpn hn ph hph y hy0 hyn hyg u hu x
      (fun w hw hbw => hyu w hw ⟨x, hx, hbw⟩) (g x) (mem_geometricGroupOfSubfield_of_fixes_constants (g x) (hg x hx).1)
      (hg x hx).2 (T x) (hT x) c (hc x hx)
  have hglob := hGlob p hp ka K hK M et hin n hn0 hpn hn ph hph y hy0 hyn hyg u hu a D ha hD
    haM hyu T (fun x _ => hT x) c hc
  have hN : ∀ x ∈ D.support, ∏ P ∈ T x, (c P : Cl K) = (((et (g x) ^ Nat.card ka)⁻¹ : (Cl K)ˣ) : Cl K) := by
    intro x hx
    have h := hloc x hx
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact (eq_inv_of_mul_eq_one_right h)
  set R := ∏ x ∈ D.support, et (g x) ^ D x with hR
  have hRq : R ^ Nat.card ka = 1 := by
    have h1 : (((∏ x ∈ D.support, ((et (g x) ^ Nat.card ka)⁻¹) ^ D x : (Cl K)ˣ)) : Cl K) = 1 := by
      rw [← hglob, Units.coe_prod]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Units.val_zpow_eq_zpow_val, hN x hx]
    have h2 := Units.val_eq_one.1 h1
    have h3 : (∏ x ∈ D.support, ((et (g x) ^ Nat.card ka)⁻¹) ^ D x) = (R ^ Nat.card ka)⁻¹ := by
      rw [hR, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [h3] at h2
    exact inv_eq_one.1 h2
  have hRn : R ^ n = 1 := by
    rw [hR, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hcop : Nat.Coprime (Nat.card ka) n := by
    rw [Nat.card_eq_fintype_card, hk]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
  have := pow_gcd_eq_one.2 ⟨hRq, hRn⟩
  rwa [hcop.gcd_eq_one, pow_one] at this

theorem reciprocity_of_weilReciprocity_of_unramified (apply_eq_root_pow_mul : TameCharacterIsKummer) (hUnit : KummerRootUnitAfterScaling) (hUin : FrobeniusQuotientMemConstantExt)
    (hFin : ConstantExtensionPlacesOverFinite) (hLoc : TameCharacterFrobeniusValue) (hGlob : FrobeniusQuotientWeilReciprocity) (hP : UnramifiedCharPowerReciprocity) : GaloisCharacterReciprocity :=
  reciprocity_of_tame_of_unramified (tameReciprocity_of_closure (tameReciprocityClosure_of_parts apply_eq_root_pow_mul hUnit hUin hFin hLoc hGlob)) hP

end FunctionFieldLFunctionRoots
end G
end PadicSections
