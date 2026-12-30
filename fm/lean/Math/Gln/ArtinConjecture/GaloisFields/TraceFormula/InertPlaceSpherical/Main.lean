import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.HeckeIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open DworkFamily.St ArtinGalois.PW ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGaloisProofs.InertOutsideComparison

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy.comparisonOutsideInertOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy.ComparisonOutsideInertOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy.ComparisonOutsideInertOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.Sx.AdelicOfLocalInertOutsideS
  intro hCS _ _ _ hCI k _ _ hbf g n v h
  obtain ⟨hinv, hn⟩ := hCS k g.c g.hc
  have hi : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0 := (hCI k hbf g.c g.hc).1
  have hQv : (g.Qi v h).w = v.1 := (g.hi v h).1
  have hcv : conjOf v.1 = v.1 := not_not.mp h
  have hw : conjOf (g.Qi v h).w = (g.Qi v h).w := by rw [hQv]; exact hcv
  exact ⟨cl1 g _ hinv hn hi hw v hQv n, cl2 g _ hinv hn hi hw v hQv n,
    fun t Φ0 Φν => ⟨adelicBounds_of_inertLocalBounds g _ hinv hn hi hw v hQv n Φν, cornerInv_of_local_invariant g _ hinv hn hi hw v hQv n Φ0,
      apply_localComponent_eq_one_of_mem_KO g _ hinv hn hi hw v hQv n Φν, apply_localComponent_act_conj_jFin g _ hinv hn hi hw v hQv n t Φ0,
      inert_hecke_identity_foldr g _ hinv hn hi hw n t Φ0 Φν⟩⟩
