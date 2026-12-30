import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SignLemma.LeftInverse
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SignLemma.HeckeOperatorCochains
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem ArtinGalois.HarmonicFormComparison.galoisSignOfDeRham_holds : ArtinGalois.HarmonicFormComparison.GaloisSignOfDeRham := by
  unfold ArtinGalois.HarmonicFormComparison.GaloisSignOfDeRham
  intro hP drg cb hex gam B D
  unfold ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology
  intro hGal
  obtain ⟨𝔞, i1, i2, i3, ρa, h1, h2, h3, hC⟩ := cb hP D hGal
  refine ⟨𝔞, i1, i2, i3, ρa, h1, h2, h3, ?_⟩
  intro wt V _ _ σ hwt U Uw S f A hn hL hsph hreg hinv hsat hne
  let j : DworkFamily.St.Qb →+* ℂ :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ρi, hext⟩ := hex D j wt σ hwt
  obtain ⟨κ, hκi, hκr, hκhk, hκgam⟩ :=
    hC j wt σ ρi hwt hext U Uw S f A hn hL hsph hreg hinv hsat hne
  obtain ⟨e0, he0i, -, he0s, hyp388, hyp387⟩ :=
    drg hP D j wt σ ρi hwt hext U Uw S f A hn hL hsph hreg hinv hsat hne D.β (Or.inl rfl)
  obtain ⟨e1, he1i, he1m, -, hyp392, hyp391⟩ :=
    drg hP D j wt σ ρi hwt hext U Uw S f A hn hL hsph hreg hinv hsat hne (D.β + 1) (Or.inr rfl)
  obtain ⟨ι, hιi, hιr, hιc⟩ := ArtinGaloisProofs.HeckeOperatorsOnCochains.assemble e0 e1 κ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) (GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1))
    (Coch D j ρi U (hn ▸ f.φ) D.β) (Coch D j ρi U (hn ▸ f.φ) (D.β + 1)) he0i (he0s rfl) he1i he1m hκi hκr
  refine ⟨ι, hιi, hιr, ?_, ?_⟩
  · intro T T' t φ ht hφ hT hT' x hx
    subst hT hT'
    have hfin := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t
    exact hιc LinearMap.id _ _ (ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin (D.β + 1))
      (ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin D.β)
      (fun y hy => ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_unique D U t (hyp392 t φ ht hφ y hy).2
        (ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_hkOp D U t hfin _ _))
      (fun y hy => ⟨(hyp388 t φ ht hφ y hy).1, ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_unique D U t (hyp388 t φ ht hφ y hy).2
        (ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_hkOp D U t hfin _ _)⟩)
      (fun ω hω => hκhk t _ _ (fun ω' _ => ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_hkOp D U t hfin _ _)
        (fun ω' _ => ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_hkOp D U t hfin _ _) ω hω)
      x hx
  · intro g α Ah J ψ hd x hx
    obtain ⟨gK, a, ha⟩ := gam D U σ g α Ah J ψ hd
    exact hιc (ρa g) _ _ (GaloisActionOnCochains D (D.β + 1) gK (AhA D g a) J) (GaloisActionOnCochains D D.β gK (AhA D g a) J)
      (fun y hy => (hyp391 g α Ah J ψ hd gK a ha y hy).2)
      (fun y hy => hyp387 g α Ah J ψ hd gK a ha y hy)
      (fun ω hω => hκgam g α Ah J ψ hd gK a ha ω hω) x hx
