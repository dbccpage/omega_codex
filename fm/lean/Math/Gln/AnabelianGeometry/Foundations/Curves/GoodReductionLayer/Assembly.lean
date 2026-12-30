import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PlaceConjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem movesRingsOffDecompositionClosure_of_transitivity (hK1b : DecompositionEqInertiaOffReductions) (hK2a : ReductionRestrictsToReduction) (hR1 : DecompositionImageCardLe)
    (hT : GenBCResConj.TransferStatement₂) (hGood : LayerReductionIsGood)
    (hfin : UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
      ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
        [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
      ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
      ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
      ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
        (grdOneH0 (l := l) N).relIndex (grdOneH N) ≠ 0) :
    MovesRingsOffDecompositionClosure := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn N hN H1 hH1 σ hσN hσ W hW
  classical
  by_contra hcon
  have hkeep : ∀ y ∈ IntermediateField.fixedField H1, (σ y ∈ W ↔ y ∈ W) := by
    intro y hy
    by_contra h
    exact hcon ⟨y, hy, h⟩
  have hGal : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have hHNc : IsClosed (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    IntermediateField.fixingSubgroup_isClosed N
  have hH0N : grdOneH0 (l := l) N ≤ grdOneH N := by
    apply Subgroup.topologicalClosure_minimal _ _ hHNc
    rw [Subgroup.closure_le]
    rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, -⟩)
    · exact Subgroup.pow_mem _ hh _
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha))
        (Subgroup.inv_mem _ hb)
    · exact hx
  have hH1N : H1 ≤ grdOneH N := by
    rw [hH1]
    exact sup_le hH0N (iSup₂_le (fun _ _ => inf_le_right))
  have hH0H1 : grdOneH0 (l := l) N ≤ H1 := by rw [hH1]; exact le_sup_left
  have hcase : ∀ W' : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W' →
      grdOneD W' ⊓ grdOneH N ≤ H1 := by
    intro W' hW'
    by_cases hg1 : ∃ gW : ℤ, 1 ≤ gW ∧
        grdOneGood (grdOneIota (k₁ := k₁) N) O (W'.comap N.val.toRingHom) gW
    · rw [hH1]
      refine le_trans ?_ le_sup_right
      exact le_iSup₂ (f := fun (W : ValuationSubring (twT k₁ L A l (Set.range S)))
        (_ : ∃ gW : ℤ, 1 ≤ gW ∧
          grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW) =>
          grdOneD W ⊓ grdOneH N) W' hg1
    by_cases hr : isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W'.comap N.val.toRingHom)
    · obtain ⟨gW, hgood⟩ := hGood hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W' hW' N hN hr
      have hgW : gW ≤ 0 := by
        by_contra h
        exact hg1 ⟨gW, by omega, hgood⟩
      have h1 := hR1 hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W' hW' N hN gW hgood
      have htn : gW.toNat = 0 := by omega
      rw [htn, mul_zero, pow_zero] at h1
      set K := (grdOneD W' ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N
      have hKN : K ≤ grdOneH N := sup_le inf_le_right hH0N
      have hne : (grdOneH0 (l := l) N).relIndex K ≠ 0 := by
        intro h0
        apply hfin hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn N hN
        rw [← Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right hKN, h0, zero_mul]
      have heq : (grdOneH0 (l := l) N).relIndex K = 1 := by omega
      rw [Subgroup.relIndex_eq_one] at heq
      exact (le_sup_left.trans heq).trans hH0H1
    ·
      have hnone : ∀ N' : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N' →
          ¬ isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W'.comap N'.val.toRingHom) := by
        intro N' hN' hr'
        have : FiniteDimensional L ↥(N ⊔ N') := IntermediateField.finiteDimensional_sup N N'
        exact hr (hK2a hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W' hW' N (N ⊔ N') this
          le_sup_left (isNonconstantReductionOver_of_le O W' N' (N ⊔ N') le_sup_right hr'))
      have hDI := hK1b hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W' hW' hnone
      intro x hx
      have hxI := hDI x hx.1
      rcases hIn W' hW' x hxI.1 hxI.2 with h1 | ⟨P, -, hP⟩
      · rw [h1]; exact H1.one_mem
      · apply hH0H1
        apply Subgroup.le_topologicalClosure
        apply Subgroup.subset_closure
        exact Or.inr ⟨hx.2, P, hP⟩
  set M := IntermediateField.fixedField H1 with hMdef
  have hGalM : IsGalois M (twT k₁ L A l (Set.range S)) := IsGalois.tower_top_of_isGalois L M _
  obtain ⟨ρ, hρ⟩ := hT M (twT k₁ L A l (Set.range S)) hGalM W (W.comap σ.toRingEquiv.toRingHom) (by
    ext m
    simp only [ValuationSubring.mem_comap]
    exact (hkeep _ m.2).symm)
  set τ : towerGaloisGroup₂ k₁ L A l (Set.range S) := ρ.restrictScalars L with hτdef
  have hτM : τ ∈ M.fixingSubgroup := fun m => ρ.commutes m
  have hH1M : H1 ≤ M.fixingSubgroup := (IntermediateField.le_iff_le H1 M).1 le_rfl
  have hclM : H1.topologicalClosure ≤ M.fixingSubgroup :=
    Subgroup.topologicalClosure_minimal _ hH1M (InfiniteGalois.fixingSubgroup_isClosed M)
  have hcl : IntermediateField.fixedField H1.topologicalClosure = M := by
    apply le_antisymm (IntermediateField.fixedField_antitone (Subgroup.le_topologicalClosure H1))
    exact (IntermediateField.le_iff_le _ _).2 hclM
  have hfix : M.fixingSubgroup = H1.topologicalClosure := by
    have := InfiniteGalois.fixingSubgroup_fixedField
      (⟨H1.topologicalClosure, Subgroup.isClosed_topologicalClosure H1⟩ :
        ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    rw [← hcl]
    exact this
  have hτc : τ ∈ H1.topologicalClosure := hfix ▸ hτM
  have hclN : H1.topologicalClosure ≤ grdOneH N :=
    Subgroup.topologicalClosure_minimal _ hH1N hHNc
  have hgD : τ * σ⁻¹ ∈ grdOneD W := by
    intro y
    have h2 := hρ (σ⁻¹ y)
    rw [ValuationSubring.mem_comap] at h2
    have h3 : σ.toRingEquiv.toRingHom (σ⁻¹ y) = y := AlgEquiv.apply_symm_apply σ y
    rw [h3] at h2
    exact h2
  have hgN : τ * σ⁻¹ ∈ grdOneH N := Subgroup.mul_mem _ (hclN hτc) (Subgroup.inv_mem _ hσN)
  have hg1 : τ * σ⁻¹ ∈ H1 := hcase W hW ⟨hgD, hgN⟩
  apply hσ
  have hs : σ = (τ * σ⁻¹)⁻¹ * τ := by group
  rw [hs]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_topologicalClosure _ hg1)) hτc


end G
end PadicSections
