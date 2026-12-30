import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.FixedVector
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.SameCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sameFam_of (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {a b : Tw.Dat} (hD : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e a b)
    (hC : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e a b) (hI : ∀ w ∈ Tw.Sf, IsoAt Tw e w a b) : ArtinGalois.PW.SameFam Tw e a b := by
  have tr := pr.tree
  obtain ⟨g, g', ω, hg, hg', c1, c2⟩ := hC
  refine ⟨g, g', member_n hg, member_n hg', hg, hg', ⟨ω, c1, c2⟩, fun w hw => ?_⟩
  obtain ⟨σ, l⟩ := comp_ex tr g (member_sph hg) w
  obtain ⟨σ', l'⟩ := comp_ex tr g' (member_sph hg') w
  refine ⟨σ, σ', l, l', ?_⟩
  rcases Finset.mem_union.1 hw with hd | hf
  · obtain ⟨f1, f1', hf1, hf1', hm1, hm1', hc⟩ := hD
    obtain ⟨ρ, ρ', lρ, lρ', hi⟩ := hc w hd
    exact iso_trans (key_iso tr hg hm1 _ hf1 w σ ρ l lρ) (iso_trans hi (key_iso tr hm1' hg' hf1' _ w ρ' σ' lρ' l'))
  · exact hI w hf g g' _ _ hg hg' σ σ' l l'

theorem count_w (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sf)
    {Mw : ℕ} (hMw : ∀ (ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ) (m : ℕ) (σ : Fin m → LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N),
      (∀ i, (σ i).SC ∧ (σ i).IsCentralCharacter ω ∧ WeilDeligneDictionary.fixed (σ i) Tw.e₀ ≠ ⊥) → (∀ i j, (σ i).Iso (σ j) → i = j) → m ≤ Mw)
    (v : Finset Tw.Dat) (hv : (↑v : Set Tw.Dat) ⊆ Tw.Floor e)
    (hcc : ∀ a ∈ v, ∀ b ∈ v, ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e a b) (hp : ∀ a ∈ v, ∀ b ∈ v, IsoAt Tw e w a b → a = b) :
    (v.card : ℝ) ≤ Mw := by
  have tr := pr.tree
  rcases v.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp
  obtain ⟨f0, hm0⟩ := hv hb0
  let g : Fin v.card ≃ v := v.equivFin.symm
  have hfl : ∀ i, ∃ f, Tw.Member e (g i).1 f := fun i => hv (g i).2
  let fm : Fin v.card → RamanujanSelberg.Form k := fun i => (hfl i).choose
  have hfm : ∀ i, Tw.Member e (g i).1 (fm i) := fun i => (hfl i).choose_spec
  have hsc : ∀ i, ∃ σ, ArtinGalois.Aut.Loc w (fm i).φ σ ∧ σ.SC := fun i => ((hfm i).2.2.2.2 w hw).2
  let cp : ∀ i, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (fm i).n := fun i => (hsc i).choose
  have hcp : ∀ i, ArtinGalois.Aut.Loc w (fm i).φ (cp i) ∧ (cp i).SC := fun i => (hsc i).choose_spec
  let τ : Fin v.card → LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N := fun i => member_n (hfm i) ▸ cp i
  have hcond : ∀ i, (τ i).SC ∧ (τ i).IsCentralCharacter ((ccU f0.cusp).comp (ArtinGaloisProofs.F8B_cen.loc w)) ∧ WeilDeligneDictionary.fixed (τ i) Tw.e₀ ≠ ⊥ := by
    intro i
    refine ⟨sc_cast _ _ (hcp i).2, ?_, fixed_cast _ _ _ (fixed_ne pr (hfm i) w hw (cp i) (hcp i).1)⟩
    have h1 := isCentralCharacter_cast (member_n (hfm i)) (cp i) (isCentralCharacter_local_component (fm i) w (cp i) (hcp i).1)
    rwa [centralCharacter_eq_of_sameCentralCharacter pr hk (hcc _ (g i).2 b0 hb0) (hfm i) hm0] at h1
  have hinj : ∀ i j, (τ i).Iso (τ j) → i = j := by
    intro i j hij
    apply g.injective
    apply Subtype.ext
    apply hp _ (g i).2 _ (g j).2
    intro f f' hf hf' hmf hmf' σ σ' l l'
    exact iso_trans (key_iso tr hmf (hfm i) hf (member_n (hfm i)) w σ (cp i) l (hcp i).1)
      (iso_trans hij (key_iso tr (hfm j) hmf' (member_n (hfm j)) hf' w (cp j) σ' (hcp j).1 l'))
  have := hMw _ v.card τ hcond hinj
  exact_mod_cast this

theorem supercuspidalFamilyCount : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSupercuspidalFamilyCount := by
  intro pr k _ _ hk Tw
  have tr := pr.tree
  have hloc := fun w : RamanujanSelberg.Pl k => pr.scFin (LocalCorrespondence.lf w) Tw.N Tw.e₀
  choose Mw hMw using hloc
  refine ⟨∏ w ∈ Tw.Sf, (Mw w : ℝ), fun e s hs hDC hsep => ?_⟩
  exact prod_count s Tw.Sf (fun w a b => IsoAt Tw e w a b) (fun w hw a ha => isoAt_refl tr w)
    (fun w hw a ha b hb h => isoAt_symm h) (fun w hw a ha b hb c hc h h' => isoAt_trans tr (hs hb) h h')
    (fun a ha b hb h => hsep a ha b hb (sameFam_of pr (hDC a ha b hb).1 (hDC a ha b hb).2 h))
    (fun w => (Mw w : ℝ))
    (fun w hw v hv hpv => count_w pr hk w hw (hMw w) v ((Finset.coe_subset.2 hv).trans hs)
      (fun a ha b hb => (hDC a (hv ha) b (hv hb)).2) hpv)

end ArtinGaloisProofs.FamilyCount
