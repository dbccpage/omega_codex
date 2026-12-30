import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualSums.MonomialRepresentations
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem ArtinGalois.EN.virtualSumReduction_holds : ArtinGalois.EN.VirtualSumReduction := by
  intro hM hB hO hD a₀ ε r hL F _ hH V a hV ha
  obtain ⟨hOx, hOk, -⟩ := hO
  obtain ⟨-, k, l, θ, θ', hθ, hθ', hsum, -⟩ := hV
  have key : ∀ η : Fam F, Monomial r η → ∃ b, HasDat η b ∧ IsVirtualSum b := by
    rintro η ⟨E, hE, h, χ, c, hn, hc, hI⟩
    have hs := ArtinGaloisProofs.GaloisClosureInductionLayers.ofForm_sph hc
    letI := ArtinGalois.Top.alg h
    have hS : OfSum r (single χ) c := ((hOx a₀ ε r hL E E).2.2.2.2.2 χ c).2 hc
    have hd := ((hM.comp a₀ ε r hL E (single χ) fun _ => hs).2 c hS).2.1
    have hdat : HasDat c (cuspFormDatum χ) := by
      rwa [ArtinGaloisProofs.GaloisClosureInductionLayers.sumDatum_single_form] at hd
    exact ⟨ind F (cuspFormDatum χ), ((hOk a₀ ε r hL F E).1 c η hI).2.2.2 _ hdat,
      ArtinGaloisProofs.GaloisClosureInductionLayers.virtual_induced_character hM hB hD hH E h χ hn hs⟩
  choose b hb hbv using fun i => key (θ i) (hθ i)
  choose b' hb' hb'v using fun j => key (θ' j) (hθ' j)
  refine ArtinGaloisProofs.GaloisClosureInductionLayers.virtual_of_ae_eq ?_ (ArtinGaloisProofs.GaloisClosureInductionLayers.virtual_int_combination (k := k + l) (Fin.append (fun _ => (1 : ℤ)) fun _ => -1)
    (Fin.append b b') fun i => Fin.addCases (fun x => by simpa using hbv x) (fun x => by simpa using hb'v x) i)
  filter_upwards [ha, eventually_all.2 hb, eventually_all.2 hb'] with v h0 h1 h2 m hm
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.GaloisClosureInductionLayers.exists_deg hM.llc (LocalCorrespondence.lf v) m
  have e := congrFun (hsum v) w
  simp only [Finset.sum_apply, Fintype.sum_option, Option.elim] at e
  rw [h0 w m hw hm, Finset.sum_congr rfl (fun j _ => h2 j w m hw hm),
    Finset.sum_congr rfl (fun i _ => h1 i w m hw hm)] at e
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib]
  rw [← e]
  ring
