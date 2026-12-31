import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.SatakeParameters
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
open ArtinGalois.Pair ArtinGalois.Aut

theorem ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.isXPar_holds : ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.IsXPar := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.IsXPar
  intro k _ _ a ε rr _ Sg r S St x hS hSt w m V hV
  have hA : EqAtAlmostAllPlaces (isobaricSumDatum St) (isobaricSumDatum S) := by
    filter_upwards [ArtinGaloisProofs.IsobaricSumParameterData.eventually_isobaricData_eq hS, ArtinGaloisProofs.IsobaricSumParameterData.eventually_isobaricData_eq hSt] with v h1 h2
    intro m _
    rw [h1, h2]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric St S hSt.1.2 hS.1.2 hA
  obtain ⟨U, hU, hsum⟩ := hV
  have key : ∀ j : Fin S.r, ∃ W : LocalCorrespondence.WD (LocalCorrespondence.lf w) (S.f j).n, HasFiniteLocalParameter rr w (S.f j).φ W ∧
      ((S.x j : ℂ) = (St.x (e.symm j) : ℂ) ∧ (S.f j).n = (St.f (e.symm j)).n ∧ HEq W (U (e.symm j))) := by
    intro j
    have hN : Near (St.f (e.symm j)) (S.f j) := by
      have := (he (e.symm j)).2
      rwa [Equiv.apply_symm_apply] at this
    have hx : S.x j = St.x (e.symm j) := by
      have := (he (e.symm j)).1
      rwa [Equiv.apply_symm_apply] at this
    have hn := ArtinGaloisProofs.IsobaricSumParameterData.n_eq_of_near _ _ (hSt.1.2 _) (hS.1.2 j) hN
    exact ⟨hn ▸ U (e.symm j), ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.nearParF_holds rr k _ _ hn w _ hN (hU _),
      by rw [hx], hn.symm, ArtinGaloisProofs.IsobaricSumParameterData.heq_tr hn _⟩
  choose W hW using key
  exact ⟨W, fun j => (hW j).1, ArtinGaloisProofs.IsobaricSumParameterData.isSum_reindex e U W _ _ (fun j => (hW j).2) hsum⟩
