import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.EpsilonMemberIndependence
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyEpsilonFactor
open ArtinGalois.Par DworkFamily.St ArtinGalois.FieldTowers
open LocalCorrespondence (lf WD)

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.Tf.EpsFam := by
  intro hP k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ a ε r f g η hDat D Φ hD hΦ u
  obtain ⟨hT, hCT, -, -, -, -, -, hLoc, -, -, hNP, -⟩ := hP
  obtain ⟨hL, hm, hg, hae, φ, ψ, ψ', hφ, hψ, hd, ht⟩ := hDat
  have ex : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := ArtinGaloisProofs.EpsilonGammaBounds.fam_mem hT i
  set f₀ := ex.choose_spec.2.choose with hf₀
  have hm₀ : Tw.Member i.1 ex.choose f₀ := ex.choose_spec.2.choose_spec
  have he : ArtinGalois.AsaiFamilyMasses.eps Tw i π u = ArtinGalois.AsaiFamilyMasses.epsF f₀ π.out.1 (1 / 2 + u) := dif_pos ex
  rw [he]
  have hs₀ := ArtinGaloisProofs.FamilyCount.member_sph hm₀
  have hsπ : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨φ₀, o₀⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL hs₀
  obtain ⟨φπ, oπ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL hsπ
  obtain ⟨η₀, t₀⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ₀ φπ
  obtain ⟨η₁, t₁⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ φπ
  obtain ⟨δ, hδ⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual φπ
  have oδ : OfForm r g δ := (hCT a ε r hL k π.out.1 g φπ δ oπ hg).1 hδ hae
  have fi : IsLocallyIsomorphicFamily ψ δ := ArtinGaloisProofs.EpsilonGammaBounds.fIso_of_ofForm hT.comp hL hg hψ oδ
  have pd := par_dual hd hδ fi
  rw [finiteEpsilon_eq_finprod hT hL hs₀ hsπ o₀ oπ t₀ hD hΦ]
  refine finprod_congr fun v => ?_
  have e1 : (η₁.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u) = (η.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u) :=
    eps_par (t₁.1 v) (ht.1 v) rfl (pd v).symm ε _ _ _
  rw [← e1]
  obtain ⟨t0, -, hF⟩ := i.2.2
  have s1 : ArtinGalois.PW.SameFam Tw i.1 t0 ex.choose := ((Set.ext_iff.1 hF ex.choose).1 ex.choose_spec.1).2
  have s2 : ArtinGalois.PW.SameFam Tw i.1 t0 τ.1 := ((Set.ext_iff.1 hF τ.1).1 τ.2.1).2
  by_cases hv : v ∈ Tw.S
  · exact eps_par (t₀.1 v) (t₁.1 v) (par_S hT hL s1 s2 hm₀ hm o₀ hφ hv) rfl ε _ _ _
  · obtain ⟨u1, u2, hdet⟩ := unramified_and_det_eq_of_notMem_S hNP hL s1 s2 hm₀ hm o₀ hφ hv (hΦ v)
    obtain ⟨b, fe, -, hb⟩ := (hLoc.2.1 a ε r hL (lf v) (D v) _ (φπ.fin v) (Φ v) (hΦ v)).1
    have hn : φ₀.n = φ.n := o₀.1.symm.trans ((ArtinGaloisProofs.FamilyCount.member_n hm₀).trans
      ((ArtinGaloisProofs.FamilyCount.member_n hm).symm.trans hφ.1))
    exact eps_unr hL.2.1 (D v) (hΦ v) hn u1 u2 hdet (t₀.1 v) (t₁.1 v) hb _

end ArtinGaloisProofs.FamilyEpsilonFactor

theorem ArtinGalois.AutomorphicHeckeAnalysis.Tf.xEpsFam_holds : ArtinGalois.AutomorphicHeckeAnalysis.Tf.XEpsFam := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Tf.XEpsFam
  exact ArtinGaloisProofs.FamilyEpsilonFactor.main
