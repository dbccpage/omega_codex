import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.TensorQuotient
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.EtaleQuotient
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.MinimalPrimeLifting
open ArtinGalois.Fam ArtinGaloisProofs.PointUniqueness
open DworkFamily.St (Ql)

theorem x_reduced {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (bb : Bse D c) :
    IsReduced (bb.X C) := by
  refine ⟨fun z ⟨k, hk⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Submodule.mem_sInf.2 ?_
  rintro _ ⟨L, iL, w, rfl, hw⟩
  letI := iL
  have h := Submodule.mem_sInf.1 hk _ ⟨L, iL, w, rfl, hw⟩
  rw [RingHom.mem_ker, map_pow] at h
  exact RingHom.mem_ker.2 (pow_eq_zero_iff'.1 h).1

theorem min_lift {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (Φ : R →+* S) (hI : ∀ a ∈ I, Φ a = 0)
    (hmin : RingHom.ker Φ ∈ I.minimalPrimes) : RingHom.ker (Ideal.Quotient.lift I Φ hI) ∈ minimalPrimes (R ⧸ I) := by
  rw [Ideal.minimalPrimes_eq_comap] at hmin
  obtain ⟨P, hP, hPe⟩ := hmin
  have e : (RingHom.ker (Ideal.Quotient.lift I Φ hI)).comap (Ideal.Quotient.mk I) = RingHom.ker Φ := by
    rw [RingHom.comap_ker, Ideal.Quotient.lift_comp_mk]
  have : P = RingHom.ker (Ideal.Quotient.lift I Φ hI) :=
    Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (hPe.trans e.symm)
  rwa [← this]

end ArtinGaloisProofs.MinimalPrimeLifting
