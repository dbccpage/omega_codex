import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.IndexBijection
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.RealRestriction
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

theorem nsmul_two_inj {α : Type} {a b : Multiset α} (h : 2 • a = 2 • b) : a = b := by
  ext x
  have := congrArg (Multiset.count x) h
  simp only [Multiset.count_nsmul] at this
  omega

section three
variable {F K₁ K₂ : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  [Algebra F K₁] [Algebra F K₂]

theorem compat (d : Dec F K₁ K₂) (i : Fin d.r) (σ₂ : K₂ →+* ℂ) (τ : d.M i →+* ℂ)
    (hτ : τ.comp (@algebraMap K₂ (d.M i) _ _ (d.a₂ i)) = σ₂) :
    (τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i))).comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂) := by
  ext x
  have := RingHom.congr_fun hτ (algebraMap F K₂ x)
  simp only [RingHom.comp_apply] at this ⊢
  rw [d.comm i x]
  exact this

theorem univ_sum {M : Type} [AddCommMonoid M] (d : Dec F K₁ K₂) (σ₂ : K₂ →+* ℂ) (f : (K₁ →+* ℂ) → M) :
    ∑ᶠ σ₁ ∈ {σ₁ : K₁ →+* ℂ | σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂)}, f σ₁ =
      ∑ i, ∑ᶠ τ ∈ {τ : d.M i →+* ℂ | τ.comp (@algebraMap K₂ (d.M i) _ _ (d.a₂ i)) = σ₂},
        f (τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i))) := by
  haveI : ∀ i, Fintype (d.M i →+* ℂ) := fun i => by letI := d.nf i; infer_instance
  refine sum_match (fun σ₁ : K₁ →+* ℂ => σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂))
    (fun i (τ : d.M i →+* ℂ) => τ.comp (@algebraMap K₂ (d.M i) _ _ (d.a₂ i)) = σ₂) f
    (fun i τ => f (τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i))))
    (fun i τ => τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i))) (fun i τ hτ => ⟨compat d i σ₂ τ hτ, rfl⟩) ?_ ?_
  · intro i j τ τ' hτ hτ' he
    exact (d.univ ℂ _ σ₂ (compat d i σ₂ τ hτ)).unique ⟨rfl, hτ⟩ ⟨he.symm, hτ'⟩
  · intro σ₁ hσ₁
    obtain ⟨⟨i, τ⟩, ⟨h₁, h₂⟩, -⟩ := d.univ ℂ σ₁ σ₂ hσ₁
    exact ⟨i, τ, h₂, h₁⟩

theorem real_iff (d : Dec F K₁ K₂) (i : Fin d.r) (σ₂ : K₂ →+* ℂ) (hσ₂ : ComplexEmbedding.IsReal σ₂)
    (τ : d.M i →+* ℂ) (hτ : τ.comp (@algebraMap K₂ (d.M i) _ _ (d.a₂ i)) = σ₂) :
    ComplexEmbedding.IsReal τ ↔ ComplexEmbedding.IsReal (τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i))) := by
  refine ⟨fun h => h.comp _, fun h => ?_⟩
  have hc := ComplexEmbedding.isReal_iff.1 h
  have h2 : (conjugate τ).comp (@algebraMap K₂ (d.M i) _ _ (d.a₂ i)) = σ₂ := by
    rw [ComplexEmbedding.conjugate_comp, hτ, ComplexEmbedding.isReal_iff.1 hσ₂]
  have h1 : (conjugate τ).comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i)) = τ.comp (@algebraMap K₁ (d.M i) _ _ (d.a₁ i)) := by
    rw [ComplexEmbedding.conjugate_comp, hc]
  have := (d.univ ℂ _ σ₂ (compat d i σ₂ τ hτ)).unique (y₁ := ⟨i, conjugate τ⟩) (y₂ := ⟨i, τ⟩) ⟨h1, h2⟩ ⟨rfl, hτ⟩
  rw [Sigma.mk.inj_iff] at this
  exact ComplexEmbedding.isReal_iff.2 (eq_of_heq this.2)

variable (d : Dec F K₁ K₂) (φ₁ : Fam K₁) (φ : Fam F) (ψ : Fam K₂) (θ : Fin d.r → Fam K₂) (h1 : Ind φ₁ φ)
  (h2 : Res φ ψ) (ρ : ∀ i, @Fam (d.M i) _ (d.nf i))
  (h3 : ∀ i, letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; Res φ₁ (ρ i) ∧ Ind (ρ i) (θ i))
include h1 h2 h3

theorem inf_co (w : InfinitePlace K₂) (hw : w.IsComplex) : ψ.co w hw = ∑ i, (θ i).co w hw := by
  rw [← Cp_embedding_of_isComplex ψ w hw, res_C φ ψ h2, ind_C φ₁ φ h1, univ_sum d w.embedding]
  refine Finset.sum_congr rfl fun i _ => ?_
  letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
  rw [← Cp_embedding_of_isComplex (θ i) w hw, ind_C (ρ i) (θ i) (h3 i).2]
  exact finsum_mem_congr rfl fun τ _ => (res_C φ₁ (ρ i) (h3 i).1 τ).symm

theorem inf_re (w : InfinitePlace K₂) (hw : w.IsReal) : ψ.re w hw = ∑ i, (θ i).re w hw := by
  apply nsmul_two_inj
  have hm : mk w.embedding = w := InfinitePlace.mk_embedding w
  have hR2 : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 hw
  have hR : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap F K₂)) := hR2.comp _
  have hv : (mk (w.embedding.comp (algebraMap F K₂))).IsReal := InfinitePlace.isReal_mk_iff.2 hR
  have hσ : (mk (w.embedding.comp (algebraMap F K₂))).embedding = w.embedding.comp (algebraMap F K₂) :=
    InfinitePlace.embedding_mk_eq_of_isReal hR
  have hmR : (mk w.embedding).IsReal := by rw [hm]; exact hw
  rw [re_congr ψ hm.symm hw hmR, res_re φ ψ h2 _ hmR hv, ind_R φ₁ φ h1 _ hv, hσ, univ_sum d w.embedding,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
  rw [ind_R (ρ i) (θ i) (h3 i).2 w hw]
  refine finsum_mem_congr rfl fun τ hτ => (res_R2 φ₁ (ρ i) (h3 i).1 τ ?_).symm
  rw [InfinitePlace.isReal_mk_iff, InfinitePlace.isReal_mk_iff]
  exact real_iff d i w.embedding hR2 τ hτ
end three
end ArtinGaloisProofs.MackeyFormulaFamilies
