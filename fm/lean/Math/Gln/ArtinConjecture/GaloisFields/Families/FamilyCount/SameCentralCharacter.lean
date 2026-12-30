import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistUnits
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

variable {k : Fld} [NumberField k] [IsCMField k]

def IsoAt (Tw : Tower2 k) (e : ℕ) (w : RamanujanSelberg.Pl k) (t t' : Tw.Dat) : Prop :=
  ∀ (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N), Tw.Member e t f → Tw.Member e t' f' →
    ∀ σ σ', ArtinGalois.Aut.Loc w f.φ σ → ArtinGalois.Aut.Loc w f'.φ σ' →
      LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

theorem isoAt_refl (tr : Tree) {Tw : Tower2 k} {e : ℕ} (w : RamanujanSelberg.Pl k) {t : Tw.Dat} : IsoAt Tw e w t t :=
  fun f f' hf hf' hm hm' σ σ' l l' => key_iso tr hm hm' hf hf' w σ σ' l l'

theorem isoAt_symm {Tw : Tower2 k} {e : ℕ} {w : RamanujanSelberg.Pl k} {t t' : Tw.Dat} (h : IsoAt Tw e w t t') :
    IsoAt Tw e w t' t :=
  fun f f' hf hf' hm hm' σ σ' l l' => iso_symm (h f' f hf' hf hm' hm σ' σ l' l)

theorem isoAt_trans (tr : Tree) {Tw : Tower2 k} {e : ℕ} {w : RamanujanSelberg.Pl k} {t t' t'' : Tw.Dat} (ht' : t' ∈ Tw.Floor e)
    (h : IsoAt Tw e w t t') (h' : IsoAt Tw e w t' t'') : IsoAt Tw e w t t'' := by
  intro f f'' hf hf'' hm hm'' σ σ'' l l''
  obtain ⟨f1, hm1⟩ := ht'
  obtain ⟨σ1, l1⟩ := comp_ex tr f1 (member_sph hm1) w
  exact iso_trans (h f f1 hf (member_n hm1) hm hm1 σ σ1 l l1) (h' f1 f'' (member_n hm1) hf'' hm1 hm'' σ1 σ'' l1 l'')

theorem deepIso_of_H (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {H : Finset (RamanujanSelberg.Pl k)}
    (hcov : ∀ w ∈ Tw.Sd, w ∈ H ∨ ∃ w₀ ∈ H, UnitaryTraceFormula.IsConjugatePlace w₀ w) {e : ℕ} {t t' : Tw.Dat} (ht : t ∈ Tw.Floor e)
    (ht' : t' ∈ Tw.Floor e) (h : ∀ w ∈ H, IsoAt Tw e w t t') : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t' := by
  have tr := pr.tree
  obtain ⟨f, hm⟩ := ht
  obtain ⟨f', hm'⟩ := ht'
  refine ⟨f, f', member_n hm, member_n hm', hm, hm', fun w hw => ?_⟩
  obtain ⟨σ, l⟩ := comp_ex tr f (member_sph hm) w
  obtain ⟨σ', l'⟩ := comp_ex tr f' (member_sph hm') w
  refine ⟨σ, σ', l, l', ?_⟩
  rcases hcov w hw with hwH | ⟨w₀, hw₀, hc⟩
  · exact h w hwH f f' _ _ hm hm' σ σ' l l'
  · obtain ⟨ρ, lρ⟩ := comp_ex tr f (member_sph hm) w₀
    obtain ⟨ρ', lρ'⟩ := comp_ex tr f' (member_sph hm') w₀
    exact member_pol pr _ _ hm hm' hc ρ ρ' lρ lρ' (h w₀ hw₀ f f' _ _ hm hm' ρ ρ' lρ lρ') σ σ' l l'

theorem centralCharacter_eq_of_sameCentralCharacter (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e t t') {f f' : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') :
    ccU f.cusp = ccU f'.cusp := by
  obtain ⟨g, g', ω, hg, hg', c1, c2⟩ := h
  have a := membersShareCentralCharacter_holds pr k hk Tw e t g f ω (fun z => (ccU f.cusp z : ℂ)) hg hm c1 (fun z x => cuspForm_scalar_mul_eq_centralCharacter_mul f.cusp z x)
  have b := membersShareCentralCharacter_holds pr k hk Tw e t' g' f' ω (fun z => (ccU f'.cusp z : ℂ)) hg' hm' c2 (fun z x => cuspForm_scalar_mul_eq_centralCharacter_mul f'.cusp z x)
  ext z
  exact (congrFun a z).symm.trans (congrFun b z)

end ArtinGaloisProofs.FamilyCount
