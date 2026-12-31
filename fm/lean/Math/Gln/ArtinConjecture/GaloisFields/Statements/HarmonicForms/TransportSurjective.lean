import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.HeckeEquivariance
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def FormTransportSurjective : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι ev Yf tw hr, FormTransportPremises D j wt σ ρi U Uw S f A M ι ev Yf tw hr →
  ∀ k (c : ArtinGalois.HarmonicCochainModel.Frm' M), AutomorphicCohomology.Form M.u.w ⊥ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) c → AutomorphicCohomology.HasFormDegree k c →
    ∃ ω : Om D j ρi U k, TfQ M ι ev Yf tw k ω = c
def ClassKunnethOfSurjective : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → CochainIffHarmonic → FormTransportSurjective → HarmonicRepIsForm → ClassTransportKunneth
def ClassInjectiveOfSurjective : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → FormTransportInjective → FormTransportSurjective → ClassTransportInjective
end ArtinGalois.HarmonicFormComparison
