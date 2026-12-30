import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SumOfCharactersStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DualSum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.DescentSumAtP
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

theorem join (hA : IndAtP) (hB : DescAtP) (hC : ConjPar) (hD : SmallPlacesAboveP) : DescP2 := by
  intro _ hFld hHk hInvariantUnderN hLoc hI hT h0 hdesc hW B D A η hη hOK hS0 _ χ hχ hbel K1 _ h φ1 hφ1 a ε r hL w hw V hV
  obtain ⟨K2, _, h2, hω2, hK2⟩ := hB hFld hHk hInvariantUnderN hLoc hI hT h0 hdesc hW B D A η hη hOK hS0 _ χ hχ hbel K1 h φ1 hφ1
  obtain ⟨φ2, hφ2⟩ := (hdesc B D A η hη K2 h2).1
  have hat := hK2 φ2 hφ2 (hA hFld hHk hInvariantUnderN hLoc hI hT h0 hdesc hW B D A η hη hOK hS0 _ χ hχ hbel K2 h2 hω2 φ2 hφ2)
  obtain ⟨U, w', e, P', hsum, hinj, hsurj, hj⟩ := hat a ε r hL w hw V hV
  refine ⟨⟨U, hsum⟩, fun V' hab hnab => ?_⟩
  by_cases hA' : (D.noR K1 h.1.1).AbP w
  · obtain ⟨σ, hσ⟩ := hD B D A _ K1 h w hw w' w' hinj (fun j => (hj j).2.2.2.2.2) hsurj (fun _ => rfl)
      (fun hn => absurd hA' hn)
    obtain rfl := hab hA'
    refine ⟨fun j => U (σ j), fun j => w' (σ j), fun j => e (σ j), fun j => P' (σ j), sum_perm hsum σ, fun j => ?_,
        fun j => (hσ j).2.2.2⟩
    obtain ⟨h1, h2', -, h3, h4, -⟩ := hj (σ j)
    exact ⟨h1, h2', (hσ j).1, h3, h4, (hσ j).2.1, (hσ j).2.2.1⟩
  · obtain ⟨U', hsum', hdu⟩ := dual_sum hsum (hnab hA')
    have hc := fun j => hC hFld hHk hInvariantUnderN hLoc hI hT h0 hdesc hW B D A η hη hOK hS0 _ χ hχ hbel a ε r hL (w' j) (P' j)
      (hj j).2.2.1 (hj j).2.2.2.1 K1 ((le_sup_right : D.F ≤ D.kF).trans h.1.1) w (e j) (U j) (U' j) (hj j).1 (hj j).2.1
      (hj j).2.2.2.2.1 (hdu j)
    choose w'' e' P'' hc using hc
    obtain ⟨σ, hσ⟩ := hD B D A _ K1 h w hw w' w'' hinj (fun j => (hj j).2.2.2.2.2) hsurj (fun ha => absurd ha hA')
      (fun _ j => (hc j).2.2.1)
    refine ⟨fun j => U' (σ j), fun j => w'' (σ j), fun j => e' (σ j), fun j => P'' (σ j), sum_perm hsum' σ, fun j => ?_,
      fun j => (hσ j).2.2.2⟩
    obtain ⟨h1, h2', -, h3, h4⟩ := hc (σ j)
    exact ⟨h1, h2', (hσ j).1, h3, h4, (hσ j).2.1, (hσ j).2.2.1⟩
end ArtinGaloisProofs.DescentSumAtP

theorem ArtinGalois.Fam.DescentLocalUnramified.n_DescP2_holds : ArtinGalois.Fam.DescentLocalUnramified.N_DescP2 := fun hA hB hC hD =>
  ArtinGaloisProofs.DescentSumAtP.join hA hB hC hD
