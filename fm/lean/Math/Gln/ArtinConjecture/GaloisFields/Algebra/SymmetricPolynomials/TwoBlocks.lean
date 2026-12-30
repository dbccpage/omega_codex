import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AlgebraicLemmas
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
open MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.TwoBlockEvaluation

variable {α β : Type} [Fintype α] [Fintype β]

theorem sumAlgEquiv_rename_sumMap (σ : α → α) (τ : β → β) (f : MvPolynomial (α ⊕ β) ℤ) :
    sumAlgEquiv ℤ α β (rename (Sum.map σ τ) f) =
      map (rename τ : MvPolynomial β ℤ →ₐ[ℤ] _).toRingHom (rename σ (sumAlgEquiv ℤ α β f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, rename_X]
    rcases i with a | a <;> simp

def gens (α β : Type) [Fintype α] [Fintype β] : Set (MvPolynomial (α ⊕ β) ℤ) :=
  Set.range (fun j : Fin (Fintype.card α) => rename Sum.inl (esymm α ℤ (j.val + 1))) ∪
  Set.range (fun j : Fin (Fintype.card β) => rename Sum.inr (esymm β ℤ (j.val + 1)))

theorem symm_mem (g : MvPolynomial β ℤ) (hg : g.IsSymmetric) :
    rename Sum.inr g ∈ Algebra.adjoin ℤ (gens α β) := by
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (R := ℤ) (σ := β) le_rfl ⟨g, hg⟩
  have hq' : (aeval (fun j : Fin (Fintype.card β) => esymm β ℤ (j.val + 1)) q) = g := by
    rw [← esymmAlgHom_apply, hq]
  rw [← hq']
  clear hq hq'
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem block_symm (f : MvPolynomial (α ⊕ β) ℤ)
    (h : ∀ (σ : Equiv.Perm α) (τ : Equiv.Perm β), rename (Sum.map σ τ) f = f) :
    f ∈ Algebra.adjoin ℤ (gens α β) := by
  set F := sumAlgEquiv ℤ α β f with hF
  have hout : F.IsSymmetric := fun σ => by
    have h1 := sumAlgEquiv_rename_sumMap (β := β) σ (1 : Equiv.Perm β) f
    rw [h σ 1] at h1
    simpa [rename_id, MvPolynomial.map_id, ← hF] using h1.symm
  have hin : ∀ d, (coeff d F).IsSymmetric := fun d τ => by
    have h1 := sumAlgEquiv_rename_sumMap (α := α) (1 : Equiv.Perm α) τ f
    rw [h 1 τ] at h1
    have h2 := congrArg (coeff d) h1
    simpa [CompatibilityTheory.MvPolynomial.coeff_map, rename_id, MvPolynomial.map_id, ← hF] using h2.symm
  let R := symmetricSubalgebra β ℤ
  let v : R →+* MvPolynomial β ℤ := R.val.toRingHom
  have hv : Function.Injective v := Subtype.val_injective
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : MvPolynomial α R, map v F₀ = F := by
    refine ⟨∑ d ∈ F.support, monomial d (⟨coeff d F, hin d⟩ : R), ?_⟩
    rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial]
    rfl
  have hsym : F₀.IsSymmetric := fun σ => by
    apply map_injective v hv
    rw [map_rename, hF₀, hout σ]
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (R := R) (σ := α) le_rfl ⟨F₀, hsym⟩
  have hq' : (aeval (fun j : Fin (Fintype.card α) => esymm α R (j.val + 1)) q) = F₀ := by
    rw [← esymmAlgHom_apply, hq]
  let ψ : MvPolynomial α R →+* MvPolynomial (α ⊕ β) ℤ :=
    (sumAlgEquiv ℤ α β).symm.toAlgHom.toRingHom.comp (map v)
  have hf : ψ F₀ = f := by simp [ψ, hF₀, hF]
  rw [← hf, ← hq']
  clear hq hq' hf
  induction q using MvPolynomial.induction_on with
  | C c =>
    have : ψ (C c) = rename Sum.inr (c : MvPolynomial β ℤ) := by
      show (sumAlgEquiv ℤ α β).symm (map v (C c)) = _
      rw [map_C, AlgEquiv.symm_apply_eq]
      show C (c : MvPolynomial β ℤ) = _
      generalize (c : MvPolynomial β ℤ) = g
      induction g using MvPolynomial.induction_on with
      | C x => simp
      | add p r hp hr => simp only [map_add, hp, hr]
      | mul_X p i hp =>
        simp only [map_mul, hp, rename_X]
        simp
    rw [aeval_C, algebraMap_eq, this]
    exact symm_mem _ c.2
  | add p r hp hr => rw [map_add, map_add]; exact add_mem hp hr
  | mul_X p i hp =>
    have : ψ (esymm α R (i.val + 1)) = rename Sum.inl (esymm α ℤ (i.val + 1)) := by
      show (sumAlgEquiv ℤ α β).symm (map v (esymm α R (i.val + 1))) = _
      rw [map_esymm, AlgEquiv.symm_apply_eq]
      simp [esymm, map_sum, map_prod]
    rw [map_mul, map_mul, aeval_X, this]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))

end ArtinGaloisProofs.TwoBlockEvaluation
