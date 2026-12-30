import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections.G.ProductTateModule

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (T T' : ThetaVarietyData K Ω)

theorem jFst_jInl (a : ThetaQuotientGroup T) : jFst T T' (jInl T T' a) = a := by
  induction a using QuotientAddGroup.induction_on with
  | H x => rfl

theorem jFst_jInr (b : ThetaQuotientGroup T') : jFst T T' (jInr T T' b) = 0 := by
  induction b using QuotientAddGroup.induction_on with
  | H x => rfl

theorem jSnd_jInl (a : ThetaQuotientGroup T) : jSnd T T' (jInl T T' a) = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H x => rfl

theorem jSnd_jInr (b : ThetaQuotientGroup T') : jSnd T T' (jInr T T' b) = b := by
  induction b using QuotientAddGroup.induction_on with
  | H x => rfl

theorem jFst_cl (A : T.M × T'.M) : jFst T T' (cl (T.prod T') A) = cl T A.1 := rfl

theorem jSnd_cl (A : T.M × T'.M) : jSnd T T' (cl (T.prod T') A) = cl T' A.2 := rfl

theorem cl_prod_eq_jInl_add_jInr (A : T.M × T'.M) :
    cl (T.prod T') A = jInl T T' (cl T A.1) + jInr T T' (cl T' A.2) := by
  have hA : (A : (T.prod T').M) = ((A.1, 0) : (T.prod T').M) + ((0, A.2) : (T.prod T').M) :=
    Prod.ext (add_zero A.1).symm (zero_add A.2).symm
  calc cl (T.prod T') A = cl (T.prod T') (((A.1, 0) : (T.prod T').M) + ((0, A.2) : (T.prod T').M)) := by
        rw [← hA]
    _ = cl (T.prod T') ((A.1, 0) : (T.prod T').M) + cl (T.prod T') ((0, A.2) : (T.prod T').M) :=
        QuotientAddGroup.mk_add _ _ _
    _ = _ := rfl

theorem eq_jInl_jFst_add_jInr_jSnd (y : ThetaQuotientGroup (T.prod T')) :
    y = jInl T T' (jFst T T' y) + jInr T T' (jSnd T T' y) := by
  induction y using QuotientAddGroup.induction_on with
  | H A => exact cl_prod_eq_jInl_add_jInr T T' A

variable {T T'} {l : ℕ} [Fact l.Prime] {n n' : Type} (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
  (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')

theorem jFst_prod_param (x : n ⊕ n' → ℚ_[l]) :
    jFst T T' (tlP ι ι' x) = ι (fun i => x (Sum.inl i)) := by
  show jFst T T' (jInl T T' _ + jInr T T' _) = _
  rw [map_add, jFst_jInl, jFst_jInr, add_zero]

theorem jSnd_prod_param (x : n ⊕ n' → ℚ_[l]) :
    jSnd T T' (tlP ι ι' x) = ι' (fun i => x (Sum.inr i)) := by
  show jSnd T T' (jInl T T' _ + jInr T T' _) = _
  rw [map_add, jSnd_jInl, jSnd_jInr, zero_add]

theorem tlP_congr (x y : n ⊕ n' → ℚ_[l]) (h1 : ι (fun i => x (Sum.inl i)) = ι (fun i => y (Sum.inl i)))
    (h2 : ι' (fun i => x (Sum.inr i)) = ι' (fun i => y (Sum.inr i))) : tlP ι ι' x = tlP ι ι' y := by
  show jInl T T' _ + jInr T T' _ = jInl T T' _ + jInr T T' _
  rw [h1, h2]

variable [Fintype n] [Fintype n']

theorem GlS_tlP_fromBlocks (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]) (g' : Matrix n' n' ℚ_[l])
    (hg : GlS ι σ g) (hg' : GlS ι' σ g') : GlS (tlP ι ι') σ (Matrix.fromBlocks g 0 0 g') := by
  intro x A hA
  have h1 : ι (fun i => x (Sum.inl i)) = cl T A.1 := by
    rw [← jFst_prod_param ι ι', hA]; rfl
  have h2 : ι' (fun i => x (Sum.inr i)) = cl T' A.2 := by
    rw [← jSnd_prod_param ι ι', hA]; rfl
  have e1 : (fun i => (Matrix.fromBlocks g 0 0 g' *ᵥ x) (Sum.inl i)) = g *ᵥ fun i => x (Sum.inl i) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
  have e2 : (fun i => (Matrix.fromBlocks g 0 0 g' *ᵥ x) (Sum.inr i)) = g' *ᵥ fun i => x (Sum.inr i) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  show jInl T T' _ + jInr T T' _ = _
  rw [e1, e2, hg _ _ h1, hg' _ _ h2, cl_prod_eq_jInl_add_jInr T T' (σ • A)]
  rfl

end PadicSections.G.ProductTateModule
