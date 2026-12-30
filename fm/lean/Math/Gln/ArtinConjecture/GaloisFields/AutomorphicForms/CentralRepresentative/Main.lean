import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.HorizontalRepresentative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.TransportIsForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RightDerivatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RepresentationDerivative
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem ArtinGalois.HarmonicFormComparison.centralInvariantRepresentative_holds : ArtinGalois.HarmonicFormComparison.CentralInvariantRepresentative := by
  unfold ArtinGalois.HarmonicFormComparison.CentralInvariantRepresentative
  intro B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x
  obtain ⟨⟨hH, -, ha, hI, hEv, hY, hTw, hch, -⟩, -, hd, hcl⟩ := hP
  obtain ⟨-, hwt, hE, hL, -⟩ := hH
  obtain rfl := ArtinGaloisProofs.CentralOneFormRepresentative.iota_eq hI
  obtain ⟨hb, χ, hχ⟩ := id hEv
  obtain ⟨s, hs⟩ := hTw
  have hfd : FiniteDimensional ℂ V := LinearEquiv.finiteDimensional (LinearEquiv.ofBijective ev hb).symm
  have htw : tw = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s := funext hs
  subst htw
  obtain ⟨hsurj, hlin, hker, -⟩ := hcl
  obtain ⟨v, hv, hcv, hvx⟩ := hsurj x
  obtain ⟨ω, hinv, hdω, hhor, hclω, hcent⟩ := ArtinGaloisProofs.CentralOneFormRepresentative.basic D j hwt hE hL d hd (ArtinGaloisProofs.CentralOneFormRepresentative.tau M)
    (ArtinGaloisProofs.CentralOneFormRepresentative.isCentralHeight_tau M hL) (ArtinGalois.HarmonicFormComparison.deRhamSqZeroOfLinearBracket_holds ArtinGalois.HarmonicFormComparison.lieDerivativeLinearCommutator_holds ArtinGalois.HarmonicFormComparison.derivedRepBilinearBracket_holds ArtinGalois.HarmonicFormComparison.chevalleyEilenbergSqZeroLinear_holds)
    i cl (fun t v v' => hlin v v' t)
    (fun v h1 h2 k u hk h3 h4 => (hker v h1 h2).2 ⟨k, u, hk, h3, h4⟩) v hv hcv
  refine ⟨ω, hinv, hdω, hhor, ?_, hclω.trans hvx⟩
  have hF := ArtinGaloisProofs.CentralOneFormRepresentative.form M hI hY hwt hE hL ha hb hχ hinv hcent
  rcases isEmpty_or_nonempty (ArtinGalois.ArchimedeanStandardDatum.δN M.l) with hδ | ⟨⟨b⟩⟩
  · convert hF using 1
    exact funext fun y => funext fun p => hδ.elim p.2
  · rw [ArtinGaloisProofs.CentralOneFormRepresentative.s_eq M hI hY hE hb b s d (hch d hd) hd hwt ha hχ]
    exact hF
