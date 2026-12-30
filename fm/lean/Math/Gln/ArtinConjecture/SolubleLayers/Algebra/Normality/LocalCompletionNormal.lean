import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinSoluble.Reduction
variable {A B : Type} [CommRing A] [CommRing B] (r : Reduction A B) (y : PrimeSpectrum B)

theorem ker_eq : RingHom.ker r.π = Ideal.span {r.u} := by
  ext a; rw [RingHom.mem_ker, r.ker, Ideal.mem_span_singleton]

noncomputable def quotEquiv : A ⧸ Ideal.span {r.u} ≃+* B :=
  (Ideal.quotEquivOfEq r.ker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective r.surj)

@[simp] theorem quotEquiv_mk (a : A) : r.quotEquiv (Ideal.Quotient.mk _ a) = r.π a := rfl

instance [IsNoetherianRing A] : IsNoetherianRing (r.O y) := CA.isNoetherianRing_adicCompletion _

instance [IsNoetherianRing A] [IsDomain B] [IsIntegrallyClosed B] : IsIntegrallyClosed (r.O y) := by
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  have := (r.atPoint y).quotEquiv.toMulEquiv.isDomain
  have := IsIntegrallyClosed.of_equiv (r.atPoint y).quotEquiv.symm
  exact CA.isIntegrallyClosed_of_quotient (r.atPoint y).u

theorem algebraMap_injective [IsNoetherianRing A] [IsDomain A] [IsDomain B] : Function.Injective (algebraMap A (r.O y)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra h
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (a := r.u) (fun hu => by simpa using hu.map r.π) h
  exact hn ((r.pow_dvd_algebraMap_iff' y _ a).1 (by simp [ha]))
end ArtinSoluble.Reduction
