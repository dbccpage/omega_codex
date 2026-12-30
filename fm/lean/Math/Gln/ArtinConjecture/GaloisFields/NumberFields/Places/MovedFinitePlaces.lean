import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisMovedFinitePlaces
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat)

lemma exists_res (K : Fld) [FiniteDimensional ℚ K] (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) :
    ∃ f : K ≃+* K, ∀ x : K, ((f x : K) : Qb) = g (x : Qb) := by
  let l : K →ₐ[ℚ] K := ((g.toAlgHom).comp K.val).codRestrict K.toSubalgebra (fun x => hg x x.2)
  have hinj : Function.Injective l := fun x y h => by
    apply Subtype.ext
    exact g.injective (congrArg Subtype.val h)
  have hbij : Function.Bijective l :=
    ⟨hinj, LinearMap.surjective_of_injective (f := l.toLinearMap) hinj⟩
  exact ⟨RingEquiv.ofBijective l.toRingHom hbij, fun x => rfl⟩

lemma main (K : Fld) [NumberField K] (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) :
    ∃ σ : 𝓞 K ≃+* 𝓞 K, ∀ (P : Ideal Zb),
      (g • P).under (𝓞 K) = (P.under (𝓞 K)).comap σ.symm.toRingHom := by
  obtain ⟨f, hf⟩ := exists_res K g hg
  refine ⟨RingOfIntegers.mapRingEquiv f, fun P => ?_⟩
  ext x
  have key : g⁻¹ • (algebraMap (𝓞 K) Zb x)
      = algebraMap (𝓞 K) Zb ((RingOfIntegers.mapRingEquiv f).symm x) := by
    apply Subtype.ext
    show g.symm (((x : K) : Qb)) = ((f.symm (x : K) : K) : Qb)
    apply g.injective
    rw [AlgEquiv.apply_symm_apply, ← hf, RingEquiv.apply_symm_apply]
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, ← key, Ideal.mem_pointwise_smul_iff_inv_smul_mem]

lemma card_comap {R : Type} [CommRing R] (e : R ≃+* R) (I : Ideal R) :
    Nat.card (R ⧸ I.comap e.toRingHom) = Nat.card (R ⧸ I) := by
  refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ e.surjective I).symm

end ArtinGaloisProofs.GaloisMovedFinitePlaces

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat)

theorem mvFn_holds : ArtinGalois.HarmonicFormComparison.MvFn := by
  unfold ArtinGalois.HarmonicFormComparison.MvFn
  intro B D g hg
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.GaloisMovedFinitePlaces.main D.K g hg.2
  have hmv : ∀ w w' : RamanujanSelberg.Pl D.K, MapsPlaceTo₅ D g w w' → w'.asIdeal = w.asIdeal.comap σ.symm.toRingHom := by
    rintro w w' ⟨P, _, hP, hP'⟩
    rw [← hP', hσ, hP]
  refine ⟨fun w => ?_, fun w w₁ w₂ h₁ h₂ => ?_, fun w₁ w₂ w' h₁ h₂ => ?_⟩
  · obtain ⟨P, hPm, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
      (le_of_eq_of_le ((RingHom.injective_iff_ker_eq_bot _).1
        (RingOfIntegers.algebraMap.injective D.K Qb)) bot_le)
    have hne : w.asIdeal.comap σ.symm.toRingHom ≠ ⊥ := fun h => w.ne_bot
      (Ideal.comap_injective_of_surjective _ σ.symm.surjective (h.trans
        (Ideal.comap_bot_of_injective _ σ.symm.injective).symm))
    refine ⟨⟨w.asIdeal.comap σ.symm.toRingHom, Ideal.comap_isPrime _ _, hne⟩, ⟨P, hPm, hP, ?_⟩, ?_⟩
    · show (g • P).under (𝓞 D.K) = w.asIdeal.comap σ.symm.toRingHom
      rw [hσ]; exact congrArg _ hP
    · unfold RamanujanSelberg.q
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
      exact_mod_cast ArtinGaloisProofs.GaloisMovedFinitePlaces.card_comap σ.symm w.asIdeal
  · exact HeightOneSpectrum.ext ((hmv w w₁ h₁).trans (hmv w w₂ h₂).symm)
  · exact HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ σ.symm.surjective
      ((hmv w₁ w' h₁).symm.trans (hmv w₂ w' h₂)))

end ArtinGalois.HarmonicFormComparison
