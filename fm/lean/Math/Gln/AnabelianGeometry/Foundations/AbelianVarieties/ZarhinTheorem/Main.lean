import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTheorem.RationalSpan
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTheorem.BlockDiagonalAction

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties Matrix PadicSections.G.TateHomSpan PadicSections.G.ProductTateModule

theorem tateCommutantStatement_of_weilPairing_basis (hZKa : ZKa) (hSm : AdjointMatrixSpanSemisimple) (hSs3 : SemisimpleAlgebraCase) (hJG : JacobianPointsPassToProducts) (hTlE : ExistsTorsionBasisWithWeilPairing) (hGs : AutomorphismMatrixIsSimilitude) (hHn : AdjointClosedUnderOperations)
    (productStatement₂ : ThetaProductStatement) : TateCommutantStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h h' T T' hT hT' hfg l _ ζ n n' _ _ ι ι' Ψ Ψ' r r' Ef z Ef' z'
    hl hζ hGc hGc' hTl hTl' φ hφ
  have hT₂ : (T.prod T').IsThetaVariety p k (h + h') := productStatement₂ p K k Ω hp hUm h h' T T' hT hT'
  have hTl₂ : IsTorsionBasisWithWeilPairing l (T.prod T') ζ (tlP ι ι') (Matrix.fromBlocks Ψ 0 0 Ψ') :=
    (hTlE p K k Ω hp hUm h h' T T' hT hT' l ζ hl hζ).2 n n' ι ι' Ψ Ψ' hTl hTl'
  have hGc₂ := hJG.2 p K k Ω hp hUm h h' T T' hT hT' r r' Ef Ef' z z' hGc hGc'
  obtain ⟨E, hEset, hEfin, hEss⟩ := hSm p K k Ω hp hUm (h + h') (T.prod T') hT₂ l ζ (n ⊕ n') (tlP ι ι')
    (Matrix.fromBlocks Ψ 0 0 Ψ') (r + r') _ _ hl hGc₂ hTl₂
  have HA := hHn p K k Ω hp hUm h h' h T T' T hT hT' hT
  have HB := hHn p K k Ω hp hUm (h + h') h (h + h') (T.prod T') T (T.prod T') hT₂ hT hT₂
  have HC := hHn p K k Ω hp hUm h (h + h') h T (T.prod T') T hT hT₂ hT
  have HD := hHn p K k Ω hp hUm h (h + h') (h + h') T (T.prod T') (T.prod T') hT hT₂ hT₂
  have HE := hHn p K k Ω hp hUm h' (h + h') h T' (T.prod T') T hT' hT₂ hT
  have HF := hHn p K k Ω hp hUm h (h + h') h' T (T.prod T') T' hT hT₂ hT'
  have adInl : IsHeightPairingAdjoint k (jInl T T') (jFst T T') := HA.2.2.2.2.2.1
  have adFst : IsHeightPairingAdjoint k (jFst T T') (jInl T T') := HC.2.1 _ _ adInl
  have adSnd : IsHeightPairingAdjoint k (jSnd T T') (jInr T T') := HE.2.1 _ _ HA.2.2.2.2.2.2
  have adε : IsHeightPairingAdjoint k ((jInl T T').comp (jFst T T')) ((jInl T T').comp (jFst T T')) :=
    HB.2.2.2.1 _ _ _ _ adFst adInl
  let ε : Matrix (n ⊕ n') (n ⊕ n') ℚ_[l] := Matrix.fromBlocks 1 0 0 0
  let u : Matrix (n ⊕ n') (n ⊕ n') ℚ_[l] := Matrix.fromBlocks 0 0 φ 0
  have hεu : ε + u = Matrix.fromBlocks 1 0 φ 0 := by
    simp [ε, u, Matrix.fromBlocks_add]
  have hMxε : Mx (tlP ι ι') (tlP ι ι') ((jInl T T').comp (jFst T T')) ε := by
    intro x
    rw [AddMonoidHom.comp_apply, jFst_prod_param]
    have e1 : (fun i => (ε *ᵥ x) (Sum.inl i)) = fun i => x (Sum.inl i) := by
      ext i
      simp [ε, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    have e2 : (fun i => (ε *ᵥ x) (Sum.inr i)) = 0 := by
      ext i
      simp [ε, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    show _ = jInl T T' (ι _) + jInr T T' (ι' _)
    rw [e1, e2, map_zero, map_zero, add_zero]
  have hεE : ε ∈ E := by
    show ε ∈ (E : Set (Matrix (n ⊕ n') (n ⊕ n') ℚ_[l]))
    rw [hEset]
    exact Submodule.subset_span ⟨_, ⟨_, adε⟩, hMxε⟩
  have hεε : ε * ε = ε := by
    simp [ε, Matrix.fromBlocks_multiply]
  have hu : (1 - ε) * u * ε = u := by
    rw [sub_mul, sub_mul, one_mul]
    simp [ε, u, Matrix.fromBlocks_multiply]
  have hstab : ∀ g, IsAutomorphismMatrix (tlP ι ι') g →
      (LinearMap.range (ε + u).mulVecLin).map g.mulVecLin ≤ LinearMap.range (ε + u).mulVecLin := by
    rintro g ⟨σ, hσ⟩
    obtain ⟨g1, hg1, -⟩ := hGs p K k Ω hp hUm h T hT l ζ n ι Ψ hl hζ hTl σ
    obtain ⟨g2, hg2, -⟩ := hGs p K k Ω hp hUm h' T' hT' l ζ n' ι' Ψ' hl hζ hTl' σ
    have hb := GlS_tlP_fromBlocks ι ι' σ g1 g2 hg1 hg2
    have hgG : g = Matrix.fromBlocks g1 0 0 g2 := by
      have h0 := matrix_eq_zero_of_norm_mulVec_le_one₂ (g - Matrix.fromBlocks g1 0 0 g2) (fun x i => by
        obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (tlP ι ι' x)
        have e1 := hσ x A hA.symm
        have e2 := hb x A hA.symm
        have e3 : tlP ι ι' ((g - Matrix.fromBlocks g1 0 0 g2) *ᵥ x) = 0 := by
          rw [Matrix.sub_mulVec, map_sub, e1, e2, sub_self]
        exact (hTl₂.1 _).1 e3 i)
      exact sub_eq_zero.mp h0
    have hcomm : g * (ε + u) = (ε + u) * g := by
      rw [hgG, hεu, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hφ σ g1 g2 hg1 hg2]
      simp
    rintro _ ⟨w, ⟨v, rfl⟩, rfl⟩
    refine ⟨g *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm]
  obtain ⟨𝒜, h𝒜, hsup⟩ := hZKa p K k Ω hp hUm (h + h') (T.prod T') hT₂ hfg l ζ (n ⊕ n') (tlP ι ι')
    (Matrix.fromBlocks Ψ 0 0 Ψ') hl hζ hTl₂ _ hstab
  have hspan : Submodule.span ℚ_[l] (E : Set (Matrix (n ⊕ n') (n ⊕ n') ℚ_[l])) =
      Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k (tlP ι ι') (tlP ι ι')) := by
    rw [hEset, span_coe_span_rat]
  have huS := @hSs3 ℚ_[l] _ _ (n ⊕ n') _ (fun a b => propDecidable (a = b)) E ε u hEfin hEss hεE hεε
    (by convert hu using 4; ext i j; simp only [Matrix.one_apply]; congr) ⟨𝒜, by rw [hspan]; exact h𝒜, hsup⟩
  rw [hspan] at huS
  let B : Matrix (n ⊕ n') (n ⊕ n') ℚ_[l] →ₗ[ℚ_[l]] Matrix n' n ℚ_[l] :=
    { toFun := fun a => a.toBlocks₂₁
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hBu : B u = φ := Matrix.toBlocks_fromBlocks₂₁ _ _ _ _
  have hBE : B '' MatricesOfMapsWithAdjoint k (tlP ι ι') (tlP ι ι') ⊆ MatricesOfMapsWithAdjoint k ι ι' := by
    rintro _ ⟨a, ⟨v, ⟨v'', hv⟩, hMx⟩, rfl⟩
    have adv : IsHeightPairingAdjoint k (v.comp (jInl T T')) ((jFst T T').comp v'') := HD.2.2.2.1 _ _ _ _ adInl hv
    have adw := HF.2.2.2.1 _ _ _ _ adv adSnd
    refine ⟨_, ⟨_, adw⟩, fun x => ?_⟩
    have e0 : jInl T T' (ι x) = tlP ι ι' (Sum.elim x 0) := by
      show _ = jInl T T' (ι _) + jInr T T' (ι' _)
      have : (fun i => (Sum.elim x 0 : n ⊕ n' → ℚ_[l]) (Sum.inr i)) = 0 := by ext i; rfl
      rw [this, map_zero, map_zero, add_zero]
      rfl
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e0, hMx, jSnd_prod_param]
    congr 1
    ext i
    simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁]
  have hmem : B u ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι') := by
    have h1 : B u ∈ (Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k (tlP ι ι') (tlP ι ι'))).map B :=
      Submodule.mem_map_of_mem huS
    rw [Submodule.map_span] at h1
    exact Submodule.span_mono hBE h1
  rw [hBu] at hmem
  exact hmem

end PadicSections.G.ZarhinThetaJacobians
