import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.ConjugateSums
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate ArtinGalois.Aut
open NumberField.InfinitePlace (mk)
open NumberField.ComplexEmbedding (conjugate)

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem sum_over {M : Type} [AddCommMonoid M] (v : InfinitePlace F) (f : InfinitePlace K → M) :
    ∑ u : {u : InfinitePlace K // u.comap (algebraMap F K) = v}, f u.1 =
      ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace K => u.comap (algebraMap F K) = v), f u :=
  (Finset.sum_subtype _ (by simp) f).symm

theorem fiberwise {M : Type} [AddCommMonoid M] (v : InfinitePlace F) (f : (K →+* ℂ) → M) :
    ∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = v.embedding}, f τ =
      ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace K => u.comap (algebraMap F K) = v),
        ((if u.embedding.comp (algebraMap F K) = v.embedding then f u.embedding else 0) +
        (if conjugate u.embedding ≠ u.embedding ∧ (conjugate u.embedding).comp (algebraMap F K) = v.embedding
          then f (conjugate u.embedding) else 0)) := by
  rw [fs3, ← Finset.sum_fiberwise_of_maps_to (g := mk)
    (t := Finset.univ.filter (fun u : InfinitePlace K => u.comap (algebraMap F K) = v))]
  · exact Finset.sum_congr rfl fun u _ => fiber u _ f
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [InfinitePlace.comap_mk, hτ, InfinitePlace.mk_embedding]

theorem over_emb (v : InfinitePlace F) (u : InfinitePlace K) (hu : u.comap (algebraMap F K) = v) :
    u.embedding.comp (algebraMap F K) = v.embedding ∨
      conjugate (u.embedding.comp (algebraMap F K)) = v.embedding :=
  over_cases v.embedding u (hu.trans (InfinitePlace.mk_embedding v).symm)

theorem ind_C_emb (φ' : Fam K) (φ : Fam F) (h : Ind φ' φ) (v : InfinitePlace F) :
    ComplexParameterAtEmbedding φ v.embedding = ∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = v.embedding}, ComplexParameterAtEmbedding φ' τ := by
  obtain ⟨-, hR, hC⟩ := h
  rw [fiberwise]
  by_cases hv : v.IsReal
  · have hσ : (mk v.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hv
    have hcv : conjugate v.embedding = v.embedding :=
      ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)
    rw [Cp_eq_resRC_of_isReal _ _ hσ, re_congr φ (InfinitePlace.mk_embedding v) hσ hv, hR v hv, sum_over v (fun u : InfinitePlace K => if h : u.IsReal then φ'.re u h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co u (InfinitePlace.not_isReal_iff_isComplex.1 h))), resRealComplex_finset_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have he : u.embedding.comp (algebraMap F K) = v.embedding := by
      rcases over_emb v u hu with e | e
      · exact e
      · rw [← ComplexEmbedding.involutive_conjugate F (u.embedding.comp (algebraMap F K)), e, hcv]
    have hce : (conjugate u.embedding).comp (algebraMap F K) = v.embedding := by
      rw [ComplexEmbedding.conjugate_comp, he, hcv]
    by_cases hur : u.IsReal
    · have hcu : conjugate u.embedding = u.embedding :=
        ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hur)
      have hm : (mk u.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hur
      rw [if_pos he, if_neg (fun h => h.1 hcu), add_zero, dif_pos hur, Cp_eq_resRC_of_isReal _ _ hm,
        re_congr φ' (InfinitePlace.mk_embedding u) hm hur]
    · have huc := InfinitePlace.not_isReal_iff_isComplex.1 hur
      have hcu : conjugate u.embedding ≠ u.embedding := by
        intro e; exact hur (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
      rw [if_pos he, if_pos ⟨hcu, hce⟩, dif_neg hur, Cp_conjugate_eq_flipC, Cp_embedding_of_isComplex φ' u huc, resRC_weilInductionComplexReal]
  · have hvc := InfinitePlace.not_isReal_iff_isComplex.1 hv
    have hnr : ¬ (mk v.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hv
    have hcv : conjugate v.embedding ≠ v.embedding := conj_ne _ hnr
    rw [Cp_embedding_of_isComplex φ v hvc, hC v hvc, sum_over v (fun u : InfinitePlace K => if h : u.IsComplex then orient v u (φ'.co u h) else 0)]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hur : ¬ u.IsReal := fun h => hv (hu ▸ h.comap _)
    have huc := InfinitePlace.not_isReal_iff_isComplex.1 hur
    have hcu : conjugate u.embedding ≠ u.embedding := by
      intro e; exact hur (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    rw [dif_pos huc]
    unfold orient
    by_cases hE : u.embedding.comp (algebraMap F K) = v.embedding
    · have hE' : ¬ (conjugate u.embedding).comp (algebraMap F K) = v.embedding := by
        rw [ComplexEmbedding.conjugate_comp, hE]; exact hcv
      rw [if_pos hE, if_pos hE, if_neg (fun h => hE' h.2), add_zero, Cp_embedding_of_isComplex φ' u huc]
    · have hE' : (conjugate u.embedding).comp (algebraMap F K) = v.embedding := by
        rw [ComplexEmbedding.conjugate_comp]
        rcases over_emb v u hu with e | e
        · exact absurd e hE
        · exact e
      rw [if_neg hE, if_neg hE, if_pos ⟨hcu, hE'⟩, zero_add, Cp_conjugate_eq_flipC, Cp_embedding_of_isComplex φ' u huc]
      rfl

theorem ind_C (φ' : Fam K) (φ : Fam F) (h : Ind φ' φ) (σ : F →+* ℂ) :
    ComplexParameterAtEmbedding φ σ = ∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = σ}, ComplexParameterAtEmbedding φ' τ := by
  have H := ind_C_emb φ' φ h (mk σ)
  rcases InfinitePlace.embedding_mk_eq σ with e | e
  · rwa [e] at H
  · rw [e, Cp_conjugate_eq_flipC, sum_conj] at H
    have H' := congrArg conjugateComplexParameter H
    rwa [conjugateComplexParameter_involutive, conjugateComplexParameter_involutive] at H'

theorem ind_R (φ' : Fam K) (φ : Fam F) (h : Ind φ' φ) (v : InfinitePlace F) (hv : v.IsReal) :
    2 • φ.re v hv = ∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = v.embedding}, R2 φ' τ := by
  obtain ⟨-, hR, -⟩ := h
  have hcv : conjugate v.embedding = v.embedding :=
    ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)
  rw [fiberwise, hR v hv, sum_over v (fun u : InfinitePlace K => if h : u.IsReal then φ'.re u h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co u (InfinitePlace.not_isReal_iff_isComplex.1 h))), Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have he : u.embedding.comp (algebraMap F K) = v.embedding := by
    rcases over_emb v u hu with e | e
    · exact e
    · rw [← ComplexEmbedding.involutive_conjugate F (u.embedding.comp (algebraMap F K)), e, hcv]
  have hce : (conjugate u.embedding).comp (algebraMap F K) = v.embedding := by
    rw [ComplexEmbedding.conjugate_comp, he, hcv]
  by_cases hur : u.IsReal
  · have hcu : conjugate u.embedding = u.embedding :=
      ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hur)
    have hm : (mk u.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hur
    rw [if_pos he, if_neg (fun h => h.1 hcu), add_zero, dif_pos hur, R2, dif_pos hm,
      re_congr φ' (InfinitePlace.mk_embedding u) hm hur]
  · have huc := InfinitePlace.not_isReal_iff_isComplex.1 hur
    have hcu : conjugate u.embedding ≠ u.embedding := by
      intro e; exact hur (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    have hm : ¬ (mk u.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hur
    rw [if_pos he, if_pos ⟨hcu, hce⟩, dif_neg hur, R2_conj, ← two_nsmul, R2, dif_neg hm,
      co_congr φ' (InfinitePlace.mk_embedding u)]

theorem res_C (φ : Fam F) (ψ : Fam K) (h : Res φ ψ) (σ : K →+* ℂ) :
    ComplexParameterAtEmbedding ψ σ = ComplexParameterAtEmbedding φ (σ.comp (algebraMap F K)) := by
  obtain ⟨-, -, hRe, hRC, hCo⟩ := h
  have H : ∀ w : InfinitePlace K, ComplexParameterAtEmbedding ψ w.embedding = ComplexParameterAtEmbedding φ (w.embedding.comp (algebraMap F K)) := by
    intro w
    have hmk := comp_mk (F := F) w
    by_cases hw : w.IsReal
    · have hv : (w.comap (algebraMap F K)).IsReal := hw.comap _
      have hm : (mk w.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hw
      have hm' : (mk (w.embedding.comp (algebraMap F K))).IsReal := by rw [hmk]; exact hv
      rw [Cp_eq_resRC_of_isReal _ _ hm, Cp_eq_resRC_of_isReal _ _ hm', re_congr ψ (InfinitePlace.mk_embedding w) hm hw, hRe w hw hv,
        re_congr φ hmk hm' hv]
    · have hwc := InfinitePlace.not_isReal_iff_isComplex.1 hw
      rw [Cp_embedding_of_isComplex ψ w hwc]
      by_cases hv : (w.comap (algebraMap F K)).IsReal
      · have hm' : (mk (w.embedding.comp (algebraMap F K))).IsReal := by rw [hmk]; exact hv
        rw [hRC w hwc hv, Cp_eq_resRC_of_isReal _ _ hm', re_congr φ hmk hm' hv]
      · have hvc := InfinitePlace.not_isReal_iff_isComplex.1 hv
        have hm' : ¬ (mk (w.embedding.comp (algebraMap F K))).IsReal := by rw [hmk]; exact hv
        have key : (mk (w.embedding.comp (algebraMap F K))).embedding = (w.comap (algebraMap F K)).embedding := by
          rw [hmk]
        rw [hCo w hwc hvc, ComplexParameterAtEmbedding, dif_neg hm', key]
        unfold orient
        split_ifs
        · exact (co_congr φ hmk _ _).symm
        · exact congrArg conjugateComplexParameter (co_congr φ hmk _ _).symm
  rcases InfinitePlace.embedding_mk_eq σ with e | e
  · rw [← e]; exact H _
  · have H' := H (mk σ)
    rw [e, ComplexEmbedding.conjugate_comp, Cp_conjugate_eq_flipC, Cp_conjugate_eq_flipC] at H'
    have H'' := congrArg conjugateComplexParameter H'
    rwa [conjugateComplexParameter_involutive, conjugateComplexParameter_involutive] at H''

theorem res_re (φ : Fam F) (ψ : Fam K) (h : Res φ ψ) (σ : K →+* ℂ) (hσ : (mk σ).IsReal)
    (hσ' : (mk (σ.comp (algebraMap F K))).IsReal) : ψ.re (mk σ) hσ = φ.re (mk (σ.comp (algebraMap F K))) hσ' :=
  h.2.2.1 (mk σ) hσ hσ'

theorem res_R2 (φ : Fam F) (ψ : Fam K) (h : Res φ ψ) (σ : K →+* ℂ)
    (hiff : (mk σ).IsReal ↔ (mk (σ.comp (algebraMap F K))).IsReal) : R2 ψ σ = R2 φ (σ.comp (algebraMap F K)) := by
  obtain ⟨-, -, hRe, -, hCo⟩ := h
  by_cases hr : (mk σ).IsReal
  · rw [R2, R2, dif_pos hr, dif_pos (hiff.1 hr)]
    exact congrArg (2 • ·) (hRe (mk σ) hr (hiff.1 hr))
  · have hr' : ¬ (mk (σ.comp (algebraMap F K))).IsReal := fun h => hr (hiff.2 h)
    rw [R2, R2, dif_neg hr, dif_neg hr',
      hCo (mk σ) (InfinitePlace.not_isReal_iff_isComplex.1 hr) (InfinitePlace.not_isReal_iff_isComplex.1 hr')]
    unfold orient
    split_ifs
    · rfl
    · exact weilInductionComplexReal_conjugateComplexParameter _
end two
end ArtinGaloisProofs.MackeyFormulaFamilies
