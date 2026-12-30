import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.ValueStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.FiniteIdeleValues
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormParameters
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain

theorem ArtinGalois.Fam.HeckeCoefficientField.heckeCharSatakeAlgebraicReduction_holds : ArtinGalois.Fam.HeckeCoefficientField.HeckeCharSatakeAlgebraicReduction := by
  intro hT hCP
  unfold ArtinGalois.Fam.HeckeCoefficientField.HeckeCharSatakeParametersAlgebraic
  intro _ L _ _ χ n hχ hpar
  obtain ⟨c, hk, hc⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists hχ.1
  have hcs := ArtinGaloisProofs.F8B_hk2.rig1 hT hχ.1 hχ.2 hk hc
  have htc : ∀ w : InfinitePlace L, w.IsComplex := fun w => IsTotallyComplex.isComplex w
  have hcC : ∀ (w : InfinitePlace L) (hw : w.IsComplex) (z : ℂˣ),
      (c (ArtinGalois.Fam.F8B_hk2.uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC (2 * n w.embedding) 0 z := by
    intro w hw z
    have hP := ((hpar w.embedding) w hw).1 rfl
    obtain ⟨q, hq, hq'⟩ := ArtinGaloisProofs.F8B_hk2.typeOf hCP hk hcs hP
    have e : q = (2 * n w.embedding, 0) := (Multiset.singleton_inj.1 hq).symm
    rw [hq' z, e]
  obtain ⟨E, hE, hval⟩ := ArtinGaloisProofs.HeckeCharacterAlgebraicity.vals_fin c hk (ArtinGaloisProofs.HeckeCharacterAlgebraicity.gc L)
    (fun x => ArtinGaloisProofs.HeckeCharacterAlgebraicity.fin_rat_mem c hk htc (fun w => n w.embedding) hcC x)
  refine ⟨E, hE, fun w a ha z hz => ?_⟩
  obtain ⟨ψ, hψ, hne, hs⟩ := ha
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.HeckeCharacterApproximation₂.unifEx w
  have h1 := ArtinGaloisProofs.F8B_hk2.cen_unif (hcs ψ hψ) hne hs ϖ hϖ
  obtain ⟨a0, rfl⟩ := Multiset.card_eq_one.1 hs.1
  rw [Multiset.mem_singleton.1 hz]
  rw [Multiset.prod_singleton] at h1
  rw [← h1]
  have e : ArtinGalois.Fam.F8B_hk2.uF w ϖ = ArtinGalois.AutZ.ofFin (ArtinGalois.AutZ.finId w ϖ) := ArtinGaloisProofs.LocalIdeleConjugation.locId_eq w ϖ
  rw [e]
  exact hval _
