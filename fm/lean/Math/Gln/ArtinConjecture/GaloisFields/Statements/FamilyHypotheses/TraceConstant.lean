import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalTrace
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
def ComplexTraceProperty : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  C.HypTr
def LocTrInE : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W) (m : Fin D.N → ℤ),
    (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 → StrictAnti m →
    ∃ (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (κ : Ql B.p), IsLocalHeckeFunction D c w h0 ∧ κ ≠ 0 ∧ κ ∈ c.Ep ∧
      ∀ σ : LocalCorrespondence.Irr (lf w) D.N, σ.Generic → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), LocalCorrespondence.WD.Iso (r _ D.N σ) V →
        LocalCorrespondence.WD.IsSum U 0 V → (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u) →
        ∀ T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)), IsLocT w h0 σ T →
          B.iC.symm (LinearMap.trace ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) T) =
            κ * (Module.finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) : Ql B.p) *
              ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (s j) u = θ j u),
                ∏ j, B.iC.symm ((U (s j)).ρ Φ 0 0) ^ m j
def TracePropertyOfLocalTrace : Prop := MuZero → CmpHIn → ArtinGalois.CuspidalCohomologyInputs.GenIn → FormPartLocalFixedVectors → LocTrInE → ComplexTraceProperty
def LocalTraceOfPrincipalSeries : Prop := ArtinGalois.PrincipalSeriesJacquet.GenericMonodromyZeroIsPrincipalSeries → LocTrInE
def CanHypTrN : Prop := RkBd → ComplexGaloisHeckeProperty → H0_hmul → ComplexHeckeOneProperty → ComplexGaloisSubgroupProperty → ComplexGaloisMulProperty → H0_form → H0_sign → ComplexLevelZeroProperty → ComplexOldformProperty → ComplexIsobaricProperty → ComplexLevelZeroIsobaricProperty → H0_bern → ComplexBernsteinProperty → H0_toral → ComplexAuxPlaceOperatorProperty → H9_iso → H9_tr → ComplexTraceProperty → @CanHypTr canSpec
end ArtinGalois.Fam
