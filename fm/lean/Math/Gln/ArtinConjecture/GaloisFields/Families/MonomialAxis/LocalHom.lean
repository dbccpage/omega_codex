import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.CharacterCongruence
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open IsLocalRing

theorem isLocalHom_of_finite {T O : Type} [CommRing T] [IsLocalRing T] [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] {d : ℕ} (f : T →+* MvPowerSeries (Fin d) O) : IsLocalHom f := by
  let χ : T →+* ResidueField O := (residue O).comp (MvPowerSeries.constantCoeff.comp f)
  have hinj : Function.Injective (RingHom.kerLift χ) := RingHom.kerLift_injective χ
  haveI : Finite (T ⧸ RingHom.ker χ) := Finite.of_injective _ hinj
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  haveI : IsDomain (T ⧸ RingHom.ker χ) := Ideal.Quotient.isDomain _
  have hmax : (RingHom.ker χ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (T ⧸ RingHom.ker χ))
  have hQ : RingHom.ker χ = maximalIdeal T := IsLocalRing.eq_maximalIdeal hmax
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ RingHom.ker χ := by rw [hQ]; exact hna
  have h0 : residue O (MvPowerSeries.constantCoeff (f a)) = 0 := hm
  rw [residue_eq_zero_iff] at h0
  have hu : IsUnit (MvPowerSeries.constantCoeff (f a)) := ha.map _
  exact h0 hu

theorem finite_res (hF : ArtinGalois.Fam.CoefficientRingProperties) {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) (k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p)
    (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) : Finite (ResidueField k.O) := by
  obtain ⟨⟨hd, hdvr, -, hfin, -⟩, -⟩ := hF B c
  let e : k.O ≃+* c.O := RingEquiv.subringCongr hk
  exact Finite.of_equiv _ (ResidueField.mapEquiv e.symm).toEquiv

end ArtinGaloisProofs.rk_ax
