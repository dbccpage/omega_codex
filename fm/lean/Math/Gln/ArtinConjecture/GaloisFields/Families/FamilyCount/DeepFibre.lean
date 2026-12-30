import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sameCC_refl {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t t := by
  obtain ⟨f, hm⟩ := ht
  obtain ⟨ω, hω⟩ := cc_ex f
  exact ⟨f, f, ω, hm, hm, hω, hω⟩

theorem sameCC_symm {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} (h : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t t') :
    ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t' t := by
  obtain ⟨f, f', ω, hm, hm', c, c'⟩ := h
  exact ⟨f', f, ω, hm', hm, c', c⟩

theorem sameCC_trans (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (descentField1 : ArtinGalois.AutomorphicHeckeAnalysis.MembersShareCentralCharacter) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ}
    {t t' t'' : Tw.Dat} (h : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t t') (h' : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t' t'') :
    ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t t'' := by
  obtain ⟨f, f1, ω, hm, hm1, c, c1⟩ := h
  obtain ⟨f2, f3, ω', hm2, hm3, c2, c3⟩ := h'
  have hω : ω = ω' := descentField1 pr k hk Tw e t' f1 f2 ω ω' hm1 hm2 c1 c2
  subst hω
  exact ⟨f, f3, ω, hm, hm3, c, c3⟩

theorem deepFibre_of (descentField1 : ArtinGalois.AutomorphicHeckeAnalysis.MembersShareCentralCharacter) (h7 : ArtinGalois.AutomorphicHeckeAnalysis.CenBoundP) (h8 : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSupercuspidalFamilyCount) :
    ArtinGalois.AutomorphicHeckeAnalysis.DeepFibreP := by
  intro pr k _ _ hk Tw
  obtain ⟨M7, hM7⟩ := h7 pr k hk Tw
  obtain ⟨M8, hM8⟩ := h8 pr k hk Tw
  refine ⟨(⌈M8⌉₊ : ℝ) * M7, fun e s hs hD hF => ?_⟩
  exact pigeon s (ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e)
    (fun a ha => sameCC_refl (hs ha))
    (fun a ha b hb h => sameCC_symm h)
    (fun a ha b hb c hc h h' => sameCC_trans pr descentField1 hk h h')
    M7 M8
    (fun u hu hp => hM7 e u ((Finset.coe_subset.2 hu).trans hs) (fun a ha b hb => hD a (hu ha) b (hu hb)) hp)
    (fun u hu hp => hM8 e u ((Finset.coe_subset.2 hu).trans hs)
      (fun a ha b hb => ⟨hD a (hu ha) b (hu hb), hp a ha b hb⟩) (fun a ha b hb h => hF a (hu ha) b (hu hb) h))

end ArtinGaloisProofs.FamilyCount
