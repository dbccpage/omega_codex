import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.Families.Bases.ExtensionToNormalisation
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.LocalizationAwayNormal

theorem away_normal {R A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] (hRA : Function.Injective (algebraMap R A)) (a : A)
    [Algebra.Etale R (Localization.Away a)] : IsIntegrallyClosed (Localization.Away a) := by
  rcases eq_or_ne a 0 with rfl | a0
  · have : Subsingleton (Localization.Away (0 : A)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) (S := Localization.Away (0 : A)) (Submonoid.mem_powers 0)
    exact (isIntegrallyClosed_iff (FractionRing (Localization.Away (0 : A)))).2
      fun {x} _ => ⟨0, Subsingleton.elim (α := FractionRing (Localization.Away (0 : A))) _ _⟩
  let S := Localization.Away a
  let L := FractionRing A
  have hu : IsUnit (algebraMap A L a) := isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A L)).2 a0)
  let i0 : S →+* L := IsLocalization.Away.lift a hu
  algebraize [i0]
  have : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun z => (IsLocalization.Away.lift_eq a hu z).symm
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A S, ← IsScalarTower.algebraMap_apply A S L, ← IsScalarTower.algebraMap_apply R A L]
  have : IsFractionRing S L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) S L
  have hL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp hRA
  refine (isIntegrallyClosed_iff L).2 fun {x} hx => ?_
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers a) x hx
  have hm' : IsIntegral R (algebraMap A L (a ^ n) * x) := isIntegral_trans _ (by simpa [Submonoid.smul_def, Algebra.smul_def] using hm)
  obtain ⟨z, w, hw, hxe⟩ := IsFractionRing.div_surjective A (algebraMap A L (a ^ n) * x)
  have w0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  obtain ⟨d, hd, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := R) (I := Ideal.span {w}) w0 (Ideal.mem_span_singleton_self w) (Algebra.IsIntegral.isIntegral w))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hd)
  obtain ⟨s, hs⟩ := ArtinGaloisProofs.f6_65.mem_of_integral hL (IsScalarTower.toAlgHom R S L) (IsFractionRing.injective S L) _ hm'
    ⟨algebraMap A S (c * z), d, d0, by
      have w1 : algebraMap A L w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).2 w0
      rw [IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply A S L, IsScalarTower.algebraMap_apply R A L, hc,
        ← hxe, map_mul, map_mul]
      rw [mul_comm (algebraMap A L w), mul_assoc, mul_div_cancel₀ _ w1]⟩
  obtain ⟨u, hu'⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := S) a).pow n).exists_left_inv
  refine ⟨u * s, ?_⟩
  rw [IsScalarTower.toAlgHom_apply] at hs
  rw [map_mul, hs, IsScalarTower.algebraMap_apply A S L (a ^ n), ← mul_assoc, ← map_mul, map_pow, hu', map_one, one_mul]

end ArtinGaloisProofs.LocalizationAwayNormal

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.normalWhereEtaleOfIwasawa_holds : ArtinGalois.Fam.NormalWhereEtaleOfIwasawa := by
  unfold ArtinGalois.Fam.NormalWhereEtaleOfIwasawa ArtinGalois.Fam.NormalWhereEtale
  intro _ B D c A _ _ _ hinj hfin a _ het
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.sr_normal (D := D) c
  exact ArtinGaloisProofs.LocalizationAwayNormal.away_normal hinj a
