import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.LocalPowers
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.SignApproximation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.GlobalCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.TwoTorsionFamily
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem exists_integral_kummer_eigenvector {F : Fld} {l : ℕ} (hl : l.Prime) {ζ : Qb} (hζ : IsPrimitiveRoot ζ l) (ζF : ζ ∈ F)
    (v : ArtinGalois.Data.PlaceOfAlgebraicClosure) (χ : AbsGaloisRat → ZMod l) (hχ : ArtinGalois.BNodes9.LocHom (ArtinGalois.Data.DecompositionGroupAt₂ F v) χ) :
    ∃ X : Qb, X ≠ 0 ∧ IsIntegral ℤ X ∧ ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g X = ζ ^ (χ g).val * X := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have z1 : ζ ^ l = 1 := hζ.pow_eq_one
  obtain ⟨hom, F1, hF1, hc⟩ := hχ
  have χ1 : χ 1 = 0 := by
    have := hom 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  obtain ⟨Y, Y0, hY⟩ := TotallyRealModularity.P.H.h90 (H := ArtinGalois.Data.DecompositionGroupAt₂ F v) (N := F1) hF1 (c := fun g => ζ ^ (χ g).val)
    (fun _ _ => pow_ne_zero _ (hζ.ne_zero hl.ne_zero))
    (fun g hg h hh => by
      rw [hom g hg h hh, zpa z1, map_pow, fixF (decompositionGroup_le_gal₂ F v hg) ζF])
    (fun g hg => by
      have := hc 1 (one_mem _) g hg
      rw [one_mul, χ1] at this
      rw [this, ZMod.val_zero, pow_zero])
  obtain ⟨d, d0, hd⟩ := int_mul Y
  refine ⟨(d : Qb) * Y, mul_ne_zero (by exact_mod_cast d0) Y0, hd, fun g hg => ?_⟩
  rw [map_mul, map_intCast, hY g hg]; ring

theorem v_int {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {x : Qb} (hx : IsIntegral ℤ x) :
    O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff _).2 (hO ⟨x, hx⟩).1

theorem lt_c {O : ValuationSubring Qb} {c x : Qb} (c0 : c ≠ 0) (h : O.valuation x < 1) :
    O.valuation c * O.valuation x < O.valuation c := by
  have vc0 : O.valuation c ≠ 0 := by simpa using c0
  by_contra hne
  push Not at hne
  have := mul_le_mul_right hne (O.valuation c)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ vc0, one_mul] at this
  exact absurd h (not_lt.2 this)

end ArtinGaloisProofs.KummerLocalPowers
