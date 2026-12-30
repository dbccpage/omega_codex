import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.ConjugateExtension
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.ConjugateForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.ArtinIsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.GaloisConjugates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

def placeUnderAlgebra {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] (u : RamanujanSelberg.Pl B) : RamanujanSelberg.Pl A :=
  u.under (𝓞 A)

section loc
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def pu (s : K ≃ₐ[F] K) (u : RamanujanSelberg.Pl K) : RamanujanSelberg.Pl K := @placeUnderAlgebra K K _ _ _ _ (algS s) u

theorem mem_conjugate_place_iff (s : K ≃ₐ[F] K) (u : RamanujanSelberg.Pl K) (x y : 𝓞 K) (h : (y : K) = s x) :
    x ∈ (pu s u).asIdeal ↔ y ∈ u.asIdeal :=
  @ArtinGaloisProofs.BaseChangeFibres.mem_under K K _ _ _ _ (algS s) u x y h

theorem conjugate_place_injective (s : K ≃ₐ[F] K) : Function.Injective (pu s) := fun u₁ u₂ h => by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  have hi : IsIntegral ℤ (s.symm (y : K)) :=
    y.2.map (s.symm.toRingEquiv.toRingHom.toIntAlgHom)
  let x : 𝓞 K := ⟨s.symm (y : K), hi⟩
  have hx : (y : K) = s x := (s.apply_symm_apply (y : K)).symm
  rw [← mem_conjugate_place_iff s u₁ x y hx, ← mem_conjugate_place_iff s u₂ x y hx, h]

theorem pu_under_eq_under (s : K ≃ₐ[F] K) (u : RamanujanSelberg.Pl K) : (pu s u).under (𝓞 F) = u.under (𝓞 F) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [ArtinGaloisProofs.BaseChangeFibres.mem_under (pu s u) x (algebraMap (𝓞 F) (𝓞 K) x) rfl,
    ArtinGaloisProofs.BaseChangeFibres.mem_under u x (algebraMap (𝓞 F) (𝓞 K) x) rfl]
  exact mem_conjugate_place_iff s u _ _ (by
    show algebraMap F K (x : F) = s (algebraMap F K (x : F))
    rw [s.commutes])

theorem inertiaDeg_pu_eq (hG : IsGalois F K) (s : K ≃ₐ[F] K) (u : RamanujanSelberg.Pl K) :
    (pu s u).asIdeal.inertiaDeg (𝓞 F) = u.asIdeal.inertiaDeg (𝓞 F) := by
  have := hG
  have h1 := pu_under_eq_under s u
  have : (pu s u).asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨by rw [← h1]; rfl⟩
  have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (u.under (𝓞 F)).asIdeal (pu s u).asIdeal u.asIdeal (K ≃ₐ[F] K)

theorem res_conjugate_place (hG : IsGalois F K) (s : K ≃ₐ[F] K) (a : Dat F) (u : RamanujanSelberg.Pl K) (m : ℕ) :
    res K a (pu s u) m = res K a u m := by
  unfold res
  rw [pu_under_eq_under, inertiaDeg_pu_eq hG]

theorem dat_conj (hG : IsGalois F K) (s : K ≃ₐ[F] K) (A' : RamanujanSelberg.RealIsobaricSum K) (a : Dat F) (h : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K a)) :
    EqAtAlmostAllPlaces (fun u m => isobaricSumDatum A' (pu s u) m) (isobaricSumDatum A') := by
  have h' : ∀ᶠ u in cofinite, ∀ m, 0 < m → isobaricSumDatum A' (pu s u) m = res K a (pu s u) m :=
    (conjugate_place_injective s).tendsto_cofinite.eventually h
  filter_upwards [h', h] with u h1 h2 m hm
  rw [h1 m hm, res_conjugate_place hG, ← h2 m hm]

theorem fr_one (s : K ≃ₐ[F] K) : @Module.finrank K K _ _ (algS s).toModule = 1 :=
  @ArtinGaloisProofs.BaseChangeFibres.finrank_of_surj K K _ _ (algS s) s.surjective

theorem res_s (s : K ≃ₐ[F] K) (b : Dat K) (u : RamanujanSelberg.Pl K) (m : ℕ) :
    @res K K _ _ _ _ (algS s) b u m = b (pu s u) m :=
  @ArtinGaloisProofs.BaseChangeFibres.res_one K K _ _ _ _ (algS s) (fr_one s) b u m

end loc
end ArtinGaloisProofs.e_conj
