import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.CubicFieldSolvable

set_option autoImplicit false
open NumberField Polynomial
open ArtinGalois.Data DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem der_anti {G : Type} [Group G] : Antitone (derivedSeries G) :=
  antitone_nat_of_succ_le (fun n => by
    rw [derivedSeries_succ]; exact Subgroup.commutator_le_left _ _)

theorem sol_N {K N : Fld} (h : CharactersWithLocalConditions.SolStep K N) :
    ∃ n, (derivedSeries (CharactersWithLocalConditions.Gal K) n).map (CharactersWithLocalConditions.Gal K).subtype ≤ CharactersWithLocalConditions.Gal N := by
  obtain ⟨-, -, hn, hs⟩ := h
  obtain ⟨n, hn0⟩ := hs.solvable
  refine ⟨n, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have := map_derivedSeries_le_derivedSeries (QuotientGroup.mk' ((CharactersWithLocalConditions.Gal N).subgroupOf (CharactersWithLocalConditions.Gal K))) n
    ⟨g, hg, rfl⟩
  rw [hn0, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  exact this

theorem totReal_of {F : Fld} [NumberField F] (h : IsTotallyReal F) : TotReal F := by
  rintro c ⟨φ, hφ⟩ x hx
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : ComplexEmbedding.IsReal ψ := InfinitePlace.isReal_mk_iff.1 (h.isReal (InfinitePlace.mk ψ))
  have e : star (φ x) = φ x := by
    have := congrArg (fun f : F →+* ℂ => f ⟨x, hx⟩) (ComplexEmbedding.isReal_iff.1 hr)
    simpa [ψ, ComplexEmbedding.conjugate_coe_eq] using this
  apply φ.injective
  rw [hφ, e]

end ArtinGaloisProofs.SolvableLayerTower
