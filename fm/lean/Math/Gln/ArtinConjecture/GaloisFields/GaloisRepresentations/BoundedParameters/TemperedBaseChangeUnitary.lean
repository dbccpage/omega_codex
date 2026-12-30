import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.PrimeStepDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.UnitaryIsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.locBdJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open DworkFamily.St (Fld Qb)

theorem unitary_of_isBaseChange_of_norm_eq_one {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (ht : ∀ v, ∀ z ∈ t v, ‖z‖ = 1) (SK : RamanujanSelberg.RealIsobaricSum K)
    (h : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK) : SK.Unitary := by
  letI := ArtinGalois.alg hkK
  haveI : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.e_e51.infinite_places₄ K
  have hS0 : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hS : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.under (𝓞 k) ∉ S := ArtinGaloisProofs.WeakTransferDataEquality.under_ae hS0
  obtain ⟨w, hw1, hw2⟩ := (h.and hS).exists
  refine ArtinGaloisProofs.BaseChangeExactness.unitary_of_sat SK (hw1 ⟨_, hw2⟩ rfl) fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, ht _ y hy, one_pow]

theorem ae_self {F : Type} [Field F] [NumberField F] (a : Dat F) : EqAtAlmostAllPlaces a a :=
  Filter.Eventually.of_forall fun _ _ _ => rfl

end ArtinGaloisProofs.locBdJ
