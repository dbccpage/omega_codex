import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.Implication
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Parameters
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology TS principalLevel₂ heckeEigensystemOfHom IsSph)
theorem isobaric_parameters_holds : CohomologyConclusionsOfHighestWeight := by
  intro hW _ hP hT
  have hPD := ArtinGalois.RCt.ParDOf_holds hW hP hT
  have hTN : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N → TopN E N :=
    fun E _ _ N hN => hT E N hN (hPD E N hN).2
  refine ⟨?_, ?_⟩
  · intro E _ _ N wt V _ _ ρ L S T _ _ a hN hwt hL θ s k x hs hx he hnI
    refine hTN E N hN wt V ρ L S T a θ s k hwt hL hs ?_ hnI
    rintro ⟨t, ht, hk⟩
    have e := he t
    rw [hk x] at e
    apply hx
    have hθ : θ t ≠ 0 := fun z => ht (RingHom.mem_ker.2 z)
    have := congrArg (fun u => algebraMap ℂ T (θ t)⁻¹ • u) e
    simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hθ] using this.symm
  · intro E _ _ N wt V _ _ ρ L S T _ _ a hN hwt hL θ s k hs hor
    by_contra hnd
    have h2 : ¬ IsIsobaricSystem N 2 S (fun v j => θ (s v j)) := by
      rcases hor with h | h
      · exact fun q => h (ArtinGaloisProofs.ParameterInduction.iso_mono q)
      · exact h.1
    obtain ⟨hr, Pi, hPi, hloc⟩ := hTN E N hN wt V ρ L S T a θ s k hwt hL hs hnd h2
    rcases hor with h | ⟨-, h⟩
    · exact h (ArtinGaloisProofs.ParameterInduction.iso_of UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds hN a θ s hL hs hPi hloc)
    · omega
end ArtinGalois.ArchimedeanStandardDatum
