import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.ReductionTheory
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.CuspParabolics
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.CuspDecay
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter Module Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange TwistedTraceFormula.C
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage)
open AutomorphicCohomology (GfN eN KfN gray)
open ArtinGalois.ArchimedeanStandardDatum (A0 LatticeDatumChoices₃ GiN SymmetricSpaceGL₂ eH)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.CuspConditionTotallyComplex
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem cuspN : ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex := by
  intro hG hD1 hD2 E _ _ n _ _ d hL
  obtain ⟨pp, pJ, pS, pC, pU, pM⟩ := czPar d hG hD1 hD2 hL
  have iv := czInv d hG hD1 hD2
  obtain ⟨rU, rF, rC⟩ := czRed d hG hD1 hD2
  let C : Cusps (SymmetricSpaceGL₂ E n) (latticeImage d.g) (KfN E n) n :=
    { par := fun j => pp {j}
      b := ht
      ctr := pC
      inv := fun j γ hγ hP x => iv γ hγ j ((pJ j γ.1).1 hP) x
      uniq := fun j γ hγ x ha hb => (pJ j γ.1).2 (rU j γ hγ x ha hb)
      right := fun j k hk u hu x => ht_right hD1 j hk hu x
      meas := fun j y => ht_meas hD1 j y
      lip := fun Q hQ => ht_lip hG hD1 hD2 Q hQ
      up := fun j x t ht0 => pU {j} j (Finset.mem_singleton_self j) x t ht0
      cmp := fun j j' hne γ hγ x t ht0 ha hb => pM j j' hne γ hγ x t ht0 ha hb
      cpt := rC }
  let F : AutomorphicCohomology.Flags C :=
    { par := pp
      mem := fun σ hσ x => pS σ hσ x
      up := pU
      flag := rF }
  exact ⟨C, F, ⟨czDec d C, fun j x => pJ j x⟩⟩
end ArtinGaloisProofs.CuspConditionTotallyComplex
theorem ArtinGalois.ArchimedeanStandardDatum.cuspN_holds : ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex := ArtinGaloisProofs.CuspConditionTotallyComplex.cuspN
