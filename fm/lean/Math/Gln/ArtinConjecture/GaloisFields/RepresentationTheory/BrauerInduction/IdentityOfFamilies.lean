import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.BrauerInduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.FixedFieldsAndAverages
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.InducedHeckeCharacters
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BrauerInductionData
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.AutomorphicParameterComparison
open LocalCorrespondence (lf)
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)

theorem brauerD (hM : Main) (hO : Ops) (hA : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) : BrauerD := by
  intro a ε r hr F L _ _ hFL hG
  obtain ⟨Γ, _, _, π, hs, hπ⟩ := setup F L hFL hG
  obtain ⟨k, n, H, ξ, hH, hsum⟩ := hM.brauer Γ 1 1
  choose M hN h f hlay hfin hres hdat htr using fun i => piece hM hO hA hr F L hFL π hs hπ (H i) (hH i) (ξ i)
  have hone : ∀ (c : ∀ i, Fam (M i)) (θ : Fin k → Fam F), (∀ i, OfForm r (f i) (c i) ∧ letI := Top.alg (h i); Ind (c i) (θ i)) →
      ∀ v w, ∑ i, (n i : ℂ) * ((θ i).fin v).tr w = 1 := by
    intro c θ hc v w
    obtain ⟨i₀, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex v
    obtain ⟨g, hgw, hg⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
    rw [Finset.sum_congr rfl fun i _ => by rw [htr i (c i) (θ i) (hc i) v i₀ hi w g hg hgw], hsum]
    simp
  choose c θ hc hI hd using hdat
  refine ⟨k, n, M, hN, h, f, fun i => ⟨hlay i, hfin i, hres i⟩, ?_, hone⟩
  filter_upwards [eventually_all.2 hd] with v hv m hm
  obtain ⟨w, hw⟩ := ex_deg hM.llc (lf v) m
  rw [show ∑ i, (n i : ℂ) * inductionAlongInclusion (h i) (cuspFormDatum (f i)) v m = ∑ i, (n i : ℂ) * ((θ i).fin v).tr w from
    Finset.sum_congr rfl fun i _ => by rw [hv i w m hw hm], hone c θ (fun i => ⟨hc i, hI i⟩) v w]
  rfl

end ArtinGaloisProofs.BrauerInductionData

theorem ArtinGalois.ConditionalReductions.nBrauerD_holds : ArtinGalois.ConditionalReductions.NBrauerD := by
  unfold ArtinGalois.ConditionalReductions.NBrauerD ArtinGalois.EN.NBrauerD
  intro hA hM hB hO
  exact ArtinGaloisProofs.BrauerInductionData.brauerD hM hO hA
