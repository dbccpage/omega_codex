import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.SupercuspidalComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ell_of_member (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hSphericalCuspFormTranslate : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sd) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : ArtinGalois.EllipticPrimeRank.Ell e σ := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs⟩, hne, hlaw⟩ := hm.2.2.2.1 w hw
  have hsp := ArtinGaloisProofs.FamilyCount.mem_space_of_sum_right_translates hSphericalCuspFormTranslate (ArtinGaloisProofs.FamilyCount.member_sph hm) f.cusp s c hs
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((ArtinGaloisProofs.FamilyCount.fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ArtinGaloisProofs.FamilyCount.cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact ArtinGaloisProofs.FamilyCount.cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := hSL k f w σ (ArtinGaloisProofs.FamilyCount.eigSub w φ' hne) (ArtinGaloisProofs.FamilyCount.eigVal w φ') φ' hl hsp hne
    hopen (fun g hg h => ArtinGaloisProofs.FamilyCount.eigVal_spec w φ' hne g hg h)
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ ArtinGaloisProofs.FamilyCount.eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, ArtinGaloisProofs.FamilyCount.eigVal_eq w φ' hne g (hlaw X g hg)]⟩

theorem sc_of_member (hTr : Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hSphericalCuspFormTranslate : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hEP : ArtinGalois.BaseChangeLemmaOfInputs.EllPar)
    {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.S)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) : σ.SC := by
  by_cases hwd : w ∈ Tw.Sd
  · have hE := ell_of_member hSL hSphericalCuspFormTranslate hm w hwd σ hl
    obtain ⟨a, ε, r, hL⟩ := hTr.llc.2.2.1
    have hn := ArtinGaloisProofs.FamilyCount.member_n hm
    have hp : f.n.Prime := hn ▸ Tw.prime
    have ho : Odd f.n := hn ▸ Tw.odd
    exact (hEP a ε r hL (LocalCorrespondence.lf w) f.n e σ hp ho hE.1 hE).2.1
  · have hwf : w ∈ Tw.Sf := by
      rcases Finset.mem_union.1 hw with h | h
      · exact absurd h hwd
      · exact h
    obtain ⟨-, σ', hl', hsc'⟩ := hm.2.2.2.2 w hwf
    exact sc_of_iso (ArtinGaloisProofs.FamilyCount.comp_uniq hTr f (ArtinGaloisProofs.FamilyCount.member_sph hm) w hl' hl) hsc'

theorem fam_mem (hTr : Tree) (Tw : Tower2 k) (i : ArtinGalois.PW.Fam Tw) : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := by
  obtain ⟨t, ht, hF⟩ := i.2.2
  refine ⟨t, ?_, ht⟩
  rw [hF]
  exact ⟨ht, ArtinGaloisProofs.FamilyCount.sameFam_refl hTr ht⟩

end ArtinGaloisProofs.SplitPlacesMass
