import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTheorem.RationalSpan
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTheorem.BlockDiagonalAction

noncomputable section

open Classical

namespace PadicSections.G.BlockMatrixPairing

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

section lin

variable {F : Type} [Field F] {n n' : Type} [Fintype n] [Fintype n']

def sL : Matrix n (n ⊕ n') F := Matrix.of fun i j => if j = Sum.inl i then 1 else 0
def sR : Matrix n' (n ⊕ n') F := Matrix.of fun i j => if j = Sum.inr i then 1 else 0
def iL : Matrix (n ⊕ n') n F := Matrix.of fun j i => if j = Sum.inl i then 1 else 0
def iR : Matrix (n ⊕ n') n' F := Matrix.of fun j i => if j = Sum.inr i then 1 else 0

theorem sL_mulVec (x : n ⊕ n' → F) : (sL : Matrix n (n ⊕ n') F) *ᵥ x = fun i => x (Sum.inl i) := by
  ext i; simp [sL, Matrix.mulVec, dotProduct]

theorem sR_mulVec (x : n ⊕ n' → F) : (sR : Matrix n' (n ⊕ n') F) *ᵥ x = fun i => x (Sum.inr i) := by
  ext i; simp [sR, Matrix.mulVec, dotProduct]

theorem iL_mulVec_eq_sumElim (w : n → F) : (iL : Matrix (n ⊕ n') n F) *ᵥ w = Sum.elim w 0 := by
  ext j; rcases j with j | j <;> simp [iL, Matrix.mulVec, dotProduct]

theorem iR_mulVec_eq_sumElim (w : n' → F) : (iR : Matrix (n ⊕ n') n' F) *ᵥ w = Sum.elim (0 : n → F) w := by
  ext j; rcases j with j | j <;> simp [iR, Matrix.mulVec, dotProduct]

theorem split (x : n ⊕ n' → F) :
    (iL : Matrix (n ⊕ n') n F) *ᵥ ((sL : Matrix n (n ⊕ n') F) *ᵥ x) +
      (iR : Matrix (n ⊕ n') n' F) *ᵥ ((sR : Matrix n' (n ⊕ n') F) *ᵥ x) = x := by
  rw [sL_mulVec, sR_mulVec, iL_mulVec_eq_sumElim, iR_mulVec_eq_sumElim]
  ext j; rcases j with j | j <;> simp

theorem projLeft_mulVec_inclLeft_mulVec (w : n → F) : (sL : Matrix n (n ⊕ n') F) *ᵥ ((iL : Matrix (n ⊕ n') n F) *ᵥ w) = w := by
  rw [iL_mulVec_eq_sumElim, sL_mulVec]; rfl

theorem projLeft_mulVec_inclRight_mulVec (w : n' → F) : (sL : Matrix n (n ⊕ n') F) *ᵥ ((iR : Matrix (n ⊕ n') n' F) *ᵥ w) = 0 := by
  rw [iR_mulVec_eq_sumElim, sL_mulVec]; rfl

theorem projRight_mulVec_inclLeft_mulVec (w : n → F) : (sR : Matrix n' (n ⊕ n') F) *ᵥ ((iL : Matrix (n ⊕ n') n F) *ᵥ w) = 0 := by
  rw [iL_mulVec_eq_sumElim, sR_mulVec]; rfl

theorem projRight_mulVec_inclRight_mulVec (w : n' → F) : (sR : Matrix n' (n ⊕ n') F) *ᵥ ((iR : Matrix (n ⊕ n') n' F) *ᵥ w) = w := by
  rw [iR_mulVec_eq_sumElim, sR_mulVec]; rfl

theorem sL_blk (g : Matrix n n F) (g' : Matrix n' n' F) (x : n ⊕ n' → F) :
    (sL : Matrix n (n ⊕ n') F) *ᵥ (Matrix.fromBlocks g 0 0 g' *ᵥ x) = g *ᵥ ((sL : Matrix n (n ⊕ n') F) *ᵥ x) := by
  rw [sL_mulVec, sL_mulVec]; ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]

theorem sR_blk (g : Matrix n n F) (g' : Matrix n' n' F) (x : n ⊕ n' → F) :
    (sR : Matrix n' (n ⊕ n') F) *ᵥ (Matrix.fromBlocks g 0 0 g' *ᵥ x) = g' *ᵥ ((sR : Matrix n' (n ⊕ n') F) *ᵥ x) := by
  rw [sR_mulVec, sR_mulVec]; ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

theorem dot_blk (A : Matrix n n F) (D : Matrix n' n' F) (x y : n ⊕ n' → F) :
    x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ y) =
      ((sL : Matrix n (n ⊕ n') F) *ᵥ x) ⬝ᵥ (A *ᵥ ((sL : Matrix n (n ⊕ n') F) *ᵥ y)) +
        ((sR : Matrix n' (n ⊕ n') F) *ᵥ x) ⬝ᵥ (D *ᵥ ((sR : Matrix n' (n ⊕ n') F) *ᵥ y)) := by
  rw [sL_mulVec, sL_mulVec, sR_mulVec, sR_mulVec]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

end lin

section tv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {l : ℕ} [Fact l.Prime]

theorem hasMatrix_comp {T T' T'' : ThetaVarietyData K Ω} {n n' n'' : Type} [Fintype n] [Fintype n']
    {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {ι'' : (n'' → ℚ_[l]) →+ ThetaQuotientGroup T''}
    {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T''} {a : Matrix n' n ℚ_[l]} {b : Matrix n'' n' ℚ_[l]}
    (hu : Mx ι ι' u a) (hw : Mx ι' ι'' w b) : Mx ι ι'' (w.comp u) (b * a) := by
  intro x
  rw [AddMonoidHom.comp_apply, hu x, hw, Matrix.mulVec_mulVec]

variable {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n] [Fintype n']

theorem hasMatrix_jFst (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') :
    Mx (tlP ι ι') ι (jFst T T') (sL : Matrix n (n ⊕ n') ℚ_[l]) := by
  intro x; rw [sL_mulVec]; exact PadicSections.G.ProductTateModule.jFst_prod_param ι ι' x

theorem hasMatrix_jSnd (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') :
    Mx (tlP ι ι') ι' (jSnd T T') (sR : Matrix n' (n ⊕ n') ℚ_[l]) := by
  intro x; rw [sR_mulVec]; exact PadicSections.G.ProductTateModule.jSnd_prod_param ι ι' x

theorem hasMatrix_jInl (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') :
    Mx ι (tlP ι ι') (jInl T T') (iL : Matrix (n ⊕ n') n ℚ_[l]) := by
  intro w
  rw [iL_mulVec_eq_sumElim]
  show _ = jInl T T' _ + jInr T T' _
  have h0 : (fun i : n' => (Sum.elim w 0 : n ⊕ n' → ℚ_[l]) (Sum.inr i)) = 0 := rfl
  rw [h0, map_zero, map_zero, add_zero]; rfl

theorem hasMatrix_jInr (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') :
    Mx ι' (tlP ι ι') (jInr T T') (iR : Matrix (n ⊕ n') n' ℚ_[l]) := by
  intro w
  rw [iR_mulVec_eq_sumElim]
  show _ = jInl T T' _ + jInr T T' _
  have h0 : (fun i : n => (Sum.elim (0 : n → ℚ_[l]) w : n ⊕ n' → ℚ_[l]) (Sum.inl i)) = 0 := rfl
  rw [h0, map_zero, map_zero, zero_add]; rfl

theorem padicMatrix_fromBlocks (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]) :
    Ψq (Matrix.fromBlocks Ψ 0 0 Ψ') = Matrix.fromBlocks (Ψq Ψ) 0 0 (Ψq Ψ') := by
  unfold Ψq
  rw [Matrix.fromBlocks_map]
  congr 1

theorem galois_matrix_unique {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} (hker : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    {σ : Ω ≃ₐ[K] Ω} {g g' : Matrix n n ℚ_[l]} (hg : GlS ι σ g) (hg' : GlS ι σ g') : g = g' := by
  have h : g - g' = 0 := by
    apply PadicSections.G.TateHomSpan.matrix_eq_zero_of_norm_mulVec_le_one₂
    intro x
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (ι x)
    have h1 := hg x A hA.symm
    have h2 := hg' x A hA.symm
    have h3 : ι ((g - g') *ᵥ x) = 0 := by
      rw [Matrix.sub_mulVec, map_sub, h1, h2, sub_self]
    exact (hker _).1 h3
  exact sub_eq_zero.1 h

end tv

end PadicSections.G.BlockMatrixPairing
