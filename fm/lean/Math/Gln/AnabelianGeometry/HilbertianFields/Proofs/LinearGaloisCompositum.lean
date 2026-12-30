import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
import Gln.AnabelianGeometry.HilbertianFields.Proofs.FaithfulRepresentationsAndComposita
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
theorem hilbertianLinearGaloisCompositum_of_linearGroupLength (tie : HilbertianFields.HilbertianOfTied) (stp : HilbertianFields.TiedOfGeneralizedDerivedSeries) (pul : HilbertianFields.GeneralizedDerivedSeriesLeKernel) (lin : HilbertianFields.LinearGroupLengthBounded) : HilbertianFields.HilbertianLinearGaloisCompositum := by
  intro K E _ _ _ _ n M hK le
  obtain ⟨c, hc⟩ := lin n
  obtain ⟨_, op⟩ := LinearGaloisCompositum.compactSpace_and_isOpen_stabilizer (K := K) (E := E)
  refine tie K E M hK ?_
  by_cases mv : MovesSomePoint (⊤ : Subgroup Gal(E/K)) (M : Set E)
  · refine stp Gal(E/K) E (M : Set E) ⊤ c op isClosed_univ mv ?_
    rintro ⟨b, m, x, hx, ne⟩
    refine ne (LinearGaloisCompositum.smul_eq_of_mem_sSup_fixingSubgroup (fun L l => ?_) (le hx))
    obtain ⟨_, _, k, _, ρ, i⟩ := l
    obtain ⟨φ, e, o⟩ := LinearGaloisCompositum.exists_restriction_hom_ker_eq_fixingSubgroup L
    obtain ⟨τ, j⟩ := LinearGaloisCompositum.exists_injective_representation_range φ ρ i
    exact e.le (pul _ _ φ c o (hc k _ _ τ j (Module.finrank_fin_fun k).le) m)
  · exact isTiedToConjugates_of_not_movesSomePoint _ mv
end HilbertianFields.HilbertianProofs
