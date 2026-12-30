import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.TraceIndependence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence (lf WD)
open CharactersWithLocalConditions

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

section sum
variable (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v))

theorem theta_conj (p : Σ u : v.Extension (𝓞 K), Quo hL M u) (g : (lf v).W) :
    M.θ ((wOf hL M p.2)⁻¹ * g * wOf hL M p.2) = p.2.out⁻¹ * M.θ g * p.2.out := by
  rw [map_mul, map_mul, map_inv, theta_wOf]

theorem term_eq (φ' : ArtinGalois.Par.Fam K) (g : (lf v).W) (T : (K →+* (lf v).Kb) → ℂ)
    (hT : ∀ (σ : K →+* (lf v).Kb) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)) g', ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ →
      ArtinGalois.InducedFamilyCharacter.Def σ e → e.Im g' g → T σ = (φ'.fin u).tr g')
    (p : Σ u : v.Extension (𝓞 K), Quo hL M u) :
    (if ∀ y, g.1.1 (emb hL M p y) = emb hL M p y then T (emb hL M p) else 0) =
      (ExtensionModel hL M p.1).ch (φ'.fin p.1.1).tr ((p.2.out⁻¹ * M.θ g * p.2.out : ↥M.pt.W) : G) := by
  by_cases hfix : ∀ y, g.1.1 (emb hL M p y) = emb hL M p y
  · rw [if_pos hfix]
    have h := (emb_fix_iff hL M p g).1 hfix
    unfold LocalCorrespondence.LocalFieldModel.ch
    rw [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ h]
    apply hT _ p.1.1 (twist (eE hL p.1) (wOf hL M p.2)) _ (cosetEmbedding_over_place hL M p) (emb_def hL M p)
    rw [twist_im]
    apply ((weil_group_fixer_holds _ _ (eE hL p.1) M (ExtensionModel hL M p.1) (point_le_extensionModel hL M p.1) (extensionModel_embedding_compat hL M p.1)).2.2.2 _ _).2
    rw [theta_conj, MulEquiv.apply_symm_apply]
  · rw [if_neg hfix]
    have h : ¬ (((p.2.out⁻¹ * M.θ g * p.2.out : ↥M.pt.W) : G) ∈ (ExtensionModel hL M p.1).pt.W) :=
      fun h => hfix ((emb_fix_iff hL M p g).2 h)
    unfold LocalCorrespondence.LocalFieldModel.ch
    rw [WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ h]

include hL M in
theorem sum_formula (φ' : ArtinGalois.Par.Fam K) (φ : ArtinGalois.Par.Fam F) (g : (lf v).W) (hInd : ArtinGalois.Par.Ind φ' φ)
    (T : (K →+* (lf v).Kb) → ℂ)
    (hT : ∀ (σ : K →+* (lf v).Kb) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)) g', ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ →
      ArtinGalois.InducedFamilyCharacter.Def σ e → e.Im g' g → T σ = (φ'.fin u).tr g') :
    (φ.fin v).tr g = ∑ᶠ σ ∈ {σ : K →+* (lf v).Kb | ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ ∧ ∀ y, g.1.1 (σ y) = σ y}, T σ := by
  let _ : ∀ u : v.Extension (𝓞 K), Fintype (Quo hL M u) := fun u => Fintype.ofFinite _
  have hU := hInd.1 v (v.Extension (𝓞 K)) (Equiv.refl _) (fun u => eE hL u) (fun u => over_eE hL u)
  rw [tr_ind M (fun u => eE hL u) (ExtensionModel hL M) (point_le_extensionModel hL M) (extensionModel_embedding_compat hL M) (fun u => φ'.fin u.1) (φ.fin v) hU g]
  have hS : {σ : K →+* (lf v).Kb | ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ ∧ ∀ y, g.1.1 (σ y) = σ y} =
      emb hL M '' {p | ∀ y, g.1.1 (emb hL M p y) = emb hL M p y} := by
    ext σ
    constructor
    · rintro ⟨hov, hfix⟩
      obtain ⟨p, hp⟩ := (cosetEmbeddingOverPlace_bijective hL M).2 ⟨σ, hov⟩
      have hp' : emb hL M p = σ := congrArg Subtype.val hp
      exact ⟨p, by rw [Set.mem_ofPred_eq, hp']; exact hfix, hp'⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨cosetEmbedding_over_place hL M p, hp⟩
  rw [hS, finsum_mem_image (emb_inj hL M).injOn, finsum_mem_def, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold WeilDeligneTheory.induceCharacter
  rw [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (M.θ g).2, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← term_eq hL M φ' g T hT ⟨u, x⟩]
  simp only [Set.indicator, Set.mem_ofPred_eq]
end sum

end ArtinGaloisProofs.InducedTraceFormula
