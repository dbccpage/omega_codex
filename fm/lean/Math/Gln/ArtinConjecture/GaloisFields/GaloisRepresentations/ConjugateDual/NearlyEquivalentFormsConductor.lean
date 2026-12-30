import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.NearlyEquivalentFormsData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem infinitesimalCharacter_eq_of_near (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hfg : ArtinGalois.Pair.Near f g) (τ : k →+* ℂ) : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g τ := by
  obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam_ex hT hr f hf
  have hφg := (hnp a ε r hr k f φ hφ).1 g hg hfg
  have hw : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have e1 := (hT.conductorInfCharCompat₂ k f hf).2.2 a ε r hr φ hφ (InfinitePlace.mk τ) hw
  have e2 := (hT.conductorInfCharCompat₂ k g hg).2.2 a ε r hr φ hφg (InfinitePlace.mk τ) hw
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · rw [h] at e1 e2; rw [e1.1, e2.1]
  · rw [h] at e1 e2
    simp only [ComplexEmbedding.conjugate, star_star] at e1 e2
    rw [e1.2, e2.2]

theorem aExp_near (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hfg : ArtinGalois.Pair.Near f g) (v : RamanujanSelberg.Pl k) : ArtinGalois.AutomorphicAnalyticInputs.aExp f v = ArtinGalois.AutomorphicAnalyticInputs.aExp g v := by
  have hn := (datF_eq_of_near hT hnp f g hf hg hfg).1
  obtain ⟨n, pos, φf, cf⟩ := f
  obtain ⟨n', pos', φg, cg⟩ := g
  dsimp only at hn
  subst hn
  unfold ArtinGalois.AutomorphicAnalyticInputs.aExp
  congr 1
  ext c
  refine forall_congr' fun a => forall_congr' fun ε => forall_congr' fun r => forall_congr' fun hr =>
    forall_congr' fun V => imp_congr_left ?_
  obtain ⟨φ, hφ⟩ := fam_ex hT hr _ hf
  have hφg := (hnp a ε r hr k _ φ hφ).1 _ hg hfg
  obtain ⟨h1, i1⟩ := (hT.compF a ε r hr k _ hf).2.2 φ hφ
  obtain ⟨h2, i2⟩ := (hT.compF a ε r hr k _ hg).2.2 φ hφg
  exact (i1 v V).trans (i2 v V).symm

theorem nearInv : ArtinGalois.AutomorphicHeckeAnalysis.NearInv := by
  intro hT hct hnp k _ _ f g hfg
  obtain ⟨hn, hd⟩ := datF_eq_of_near hT hnp f.1 g.1 f.2.1 g.2.1 hfg
  refine ⟨hn, ?_, hd⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  simp only [aExp_near hT hnp f.1 g.1 f.2.1 g.2.1 hfg, infinitesimalCharacter_eq_of_near hT hnp f.1 g.1 f.2.1 g.2.1 hfg]

end
end ArtinGaloisProofs.a12_b41
