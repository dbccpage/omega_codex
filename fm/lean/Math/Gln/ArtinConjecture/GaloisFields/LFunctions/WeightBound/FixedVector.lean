import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ConductorLowerBound
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.FixedVector
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem ellLoc (hsp : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) : ArtinGalois.EntirenessBoundedConductor.EllLoc := by
  intro k _ _ f e w σ hs hell hl
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs'⟩, hne, hlaw⟩ := hell
  have hsp2 := ArtinGaloisProofs.FamilyCount.mem_space_of_sum_right_translates hsp hs f.cusp s c hs'
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((ArtinGaloisProofs.FamilyCount.fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset (ArtinGaloisProofs.FamilyCount.cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact ArtinGaloisProofs.FamilyCount.cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := hsl k f w σ (ArtinGaloisProofs.FamilyCount.eigSub w φ' hne) (ArtinGaloisProofs.FamilyCount.eigVal w φ') φ' hl hsp2
    hne hopen (fun g hg h => ArtinGaloisProofs.FamilyCount.eigVal_spec w φ' hne g hg h)
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ ArtinGaloisProofs.FamilyCount.eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, ArtinGaloisProofs.FamilyCount.eigVal_eq w φ' hne g (hlaw X g hg)]⟩

section fix
variable {k : Fld} [NumberField k] [IsCMField k]

theorem fixed_ne' (hsp : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sf) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : WeilDeligneDictionary.fixed σ Tw.e₀ ≠ ⊥ := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := (hm.2.2.2.2 w hw).1
  have hsf := member_sph Tw hm
  have hsp2 := ArtinGaloisProofs.FamilyCount.mem_space_of_sum_right_translates hsp hsf f.cusp s c hs
  have hcond : ∀ g : GL (Fin f.n) (w.adicCompletion k), g ∈ RamanujanSelberg.KO w f.n →
      (∀ i j : Fin f.n, i.val + 1 = f.n → Valued.v (g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) ≤
        Valued.v (ϖ.val ^ Tw.e₀)) → g ∈ ArtinGaloisProofs.FamilyCount.fixSub w φ' := by
    intro g hg hc h
    refine hfix g hg (fun i j hi => ?_) h
    have := hc i j hi
    rw [Matrix.one_apply] at this
    by_cases hij : i = j
    · subst hij; simpa using this
    · rw [if_neg hij] at this; rw [if_neg (fun h => hij h.symm)]; exact this
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((ArtinGaloisProofs.FamilyCount.fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset (ArtinGaloisProofs.FamilyCount.cong_nhds (ϖ ^ (Tw.e₀ + 1))) ?_)
    intro g hg
    have hv1 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) < 1 := by
      rw [Units.val_pow_eq_pow_val, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by omega)
    have hv2 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) ≤
        Valued.v (ϖ.val ^ Tw.e₀) := by
      rw [Units.val_pow_eq_pow_val, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ]
      exact WithZero.exp_le_exp.2 (by omega)
    exact hcond g (ArtinGaloisProofs.FamilyCount.mem_maximalCompact_of_close_to_one g fun i j => (hg i j).trans_lt hv1)
      (fun i j _ => (hg i j).trans hv2)
  obtain ⟨a, ha, hact⟩ := hsl k f w σ (ArtinGaloisProofs.FamilyCount.fixSub w φ') (fun _ => 1) φ' hl hsp2 hne hopen
    (fun g hg h => by rw [one_mul]; exact hg h)
  intro hbot
  apply ha
  have ha' : a ∈ WeilDeligneDictionary.fixed σ Tw.e₀ := by
    unfold WeilDeligneDictionary.fixed
    simp only [Submodule.mem_iInf]
    intro kk hk
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have := hact kk (hcond kk hk.1 (fun i j hi => ArtinGaloisProofs.FamilyCount.val_le_of_norm hϖ Tw.e₀ (hk.2 i j hi)))
    rw [one_smul] at this
    exact this
  rw [hbot] at ha'
  exact (Submodule.mem_bot ℂ).1 ha'
end fix

theorem localWeight_cast {x : LocalCorrespondence.LF} {n m : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (h : n = m) (V : LocalCorrespondence.WD x n) : weilDeligneArtinConductor ε (h ▸ V) = weilDeligneArtinConductor ε V := by
  subst h; rfl

theorem fixBd : ArtinGaloisProofs.a12_wt.FixBd := by
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ hk Tw
  refine ⟨Tw.e₀, ?_⟩
  intro a ε r hIsL e t f φ hmem hφ v hv
  have hsf := member_sph Tw hmem
  obtain ⟨⟨σ, hloc, hgen⟩, -⟩ := (ht.compF a ε r hIsL k f hsf).1 v
  have hfix := fixed_ne' hsp hsl hmem v hv σ hloc
  have hcnd := haw a ε r hIsL (LocalCorrespondence.lf v) f.n (r (LocalCorrespondence.lf v) f.n σ)
  have hnew := ((hco.2.2 a ε r hIsL).2 (LocalCorrespondence.lf v) f.n σ (weilDeligneArtinConductor ε (r (LocalCorrespondence.lf v) f.n σ)) f.pos hgen hcnd.1).2
  have hle : weilDeligneArtinConductor ε (r (LocalCorrespondence.lf v) f.n σ) ≤ Tw.e₀ := by
    by_contra h
    exact hfix (hnew _ (lt_of_not_ge h))
  obtain ⟨h, hpar⟩ := (ht.compF a ε r hIsL k f hsf).2.2 φ hφ
  have hiso := (hpar v (r (LocalCorrespondence.lf v) f.n σ)).1 ⟨σ, hloc, wd_iso_refl _⟩
  have e1 := ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso (ε := ε) hiso
  rw [localWeight_cast] at e1
  rw [← e1]; exact hle
end ArtinGaloisProofs.a12_wt
