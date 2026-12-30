import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ComponentsIsomorphic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem cc_ex (f : RamanujanSelberg.Form k) : ∃ ω, ArtinGalois.PW.HasCentralCharacter₂ f ω :=
  ⟨fun z => (f.cusp.cen z).choose, fun z g => (f.cusp.cen z).choose_spec g⟩

theorem sameFam_refl (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) :
    ArtinGalois.PW.SameFam Tw e t t := by
  obtain ⟨f, hm⟩ := ht
  obtain ⟨ω, hω⟩ := cc_ex f
  refine ⟨f, f, member_n hm, member_n hm, hm, hm, ⟨ω, hω, hω⟩, fun w _ => ?_⟩
  obtain ⟨σ, hσ⟩ := comp_ex tr f (member_sph hm) w
  exact ⟨σ, σ, hσ, hσ, iso_refl _⟩

theorem sameFam_symm {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} (h : ArtinGalois.PW.SameFam Tw e t t') :
    ArtinGalois.PW.SameFam Tw e t' t := by
  obtain ⟨f, f', hf, hf', hm, hm', ⟨ω, c, c'⟩, hc⟩ := h
  refine ⟨f', f, hf', hf, hm', hm, ⟨ω, c', c⟩, fun w hw => ?_⟩
  obtain ⟨σ, σ', l, l', i⟩ := hc w hw
  exact ⟨σ', σ, l', l, iso_symm i⟩

theorem sameFam_trans (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (tr : Tree) (descentField1 : ArtinGalois.AutomorphicHeckeAnalysis.MembersShareCentralCharacter) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ}
    {t t' t'' : Tw.Dat} (h : ArtinGalois.PW.SameFam Tw e t t') (h' : ArtinGalois.PW.SameFam Tw e t' t'') :
    ArtinGalois.PW.SameFam Tw e t t'' := by
  obtain ⟨f, f1, hf, hf1, hm, hm1, ⟨ω, c, c1⟩, hc⟩ := h
  obtain ⟨f2, f3, hf2, hf3, hm2, hm3, ⟨ω', c2, c3⟩, hc'⟩ := h'
  have hω : ω = ω' := descentField1 pr k hk Tw e t' f1 f2 ω ω' hm1 hm2 c1 c2
  subst hω
  refine ⟨f, f3, hf, hf3, hm, hm3, ⟨ω, c, c3⟩, fun w hw => ?_⟩
  obtain ⟨σ, σ1, l, l1, i1⟩ := hc w hw
  obtain ⟨σ2, σ3, l2, l3, i3⟩ := hc' w hw
  exact ⟨σ, σ3, l, l3, iso_trans i1 (iso_trans (key_iso tr hm1 hm2 hf1 hf2 w σ1 σ2 l1 l2) i3)⟩

theorem deep_refl (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) :
    ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t := by
  obtain ⟨f, hm⟩ := ht
  refine ⟨f, f, member_n hm, member_n hm, hm, hm, fun w _ => ?_⟩
  obtain ⟨σ, hσ⟩ := comp_ex tr f (member_sph hm) w
  exact ⟨σ, σ, hσ, hσ, iso_refl _⟩

theorem deep_symm {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} (h : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t') :
    ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t' t := by
  obtain ⟨f, f', hf, hf', hm, hm', hc⟩ := h
  refine ⟨f', f, hf', hf, hm', hm, fun w hw => ?_⟩
  obtain ⟨σ, σ', l, l', i⟩ := hc w hw
  exact ⟨σ', σ, l', l, iso_symm i⟩

theorem deep_trans (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t t' t'' : Tw.Dat} (h : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t')
    (h' : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t' t'') : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t'' := by
  obtain ⟨f, f1, hf, hf1, hm, hm1, hc⟩ := h
  obtain ⟨f2, f3, hf2, hf3, hm2, hm3, hc'⟩ := h'
  refine ⟨f, f3, hf, hf3, hm, hm3, fun w hw => ?_⟩
  obtain ⟨σ, σ1, l, l1, i1⟩ := hc w hw
  obtain ⟨σ2, σ3, l2, l3, i3⟩ := hc' w hw
  exact ⟨σ, σ3, l, l3, iso_trans i1 (iso_trans (key_iso tr hm1 hm2 hf1 hf2 w σ1 σ2 l1 l2) i3)⟩

theorem tree_of_prem (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) : Tree := pr.tree

theorem familyRelationsAreEquivalences_of_centralCharacter (descentField1 : ArtinGalois.AutomorphicHeckeAnalysis.MembersShareCentralCharacter) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyRelationsAreEquivalences := by
  intro pr k _ _ hk Tw e t ht t' ht' t'' ht''
  have tr := tree_of_prem pr
  exact ⟨⟨sameFam_refl tr ht, fun h h' => sameFam_trans pr tr descentField1 hk h h', sameFam_symm⟩,
    ⟨deep_refl tr ht, fun h h' => deep_trans tr h h', deep_symm⟩⟩

end ArtinGaloisProofs.FamilyCount
