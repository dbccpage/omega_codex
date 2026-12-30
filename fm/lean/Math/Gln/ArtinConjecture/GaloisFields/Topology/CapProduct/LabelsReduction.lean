import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapLabels
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem vectorChainEval_add (X : Setup K N) (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (z z' : VCh X) :
    evV X F (z + z') = evV X F z + evV X F z' := by
  unfold evV
  exact Finsupp.sum_add_index' (fun x => map_zero _) (fun x v v' => map_add _ v v')

theorem vectorChainBoundary_add (X : Setup K N) (z z' : VCh X) : bdV X (z + z') = bdV X z + bdV X z' := by
  unfold bdV
  refine Finsupp.sum_add_index' (fun x => ?_) (fun x v v' => ?_)
  · simp
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_add, Finsupp.single_add]

theorem not_spans_of_mem_support_add (X : Setup K N) (b b' : VCh X) (h : ∀ x ∈ b.support, ¬ ArtinSoluble.L.Op.Spans x.1)
    (h' : ∀ x ∈ b'.support, ¬ ArtinSoluble.L.Op.Spans x.1) : ∀ x ∈ (b + b').support, ¬ ArtinSoluble.L.Op.Spans x.1 := by
  intro x hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with hx | hx
  · exact h x hx
  · exact h' x hx
end

theorem join (h1 : LabelledCapsHomologous) (h2 : CapOne) : ArtinGalois.FineFundamentalChainCap.LabelledCapFine := by
  unfold ArtinGalois.FineFundamentalChainCap.LabelledCapFine
  intro K _ _ N X o hm c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm' _
  obtain ⟨w1, b1, hb1, e1⟩ := h1 K N X o c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm'
  obtain ⟨w2, b2, hb2, e2⟩ := h2 K N X o hm c₁ ch' L ϑ hS hc₁ (lt_of_le_of_lt hc₁c hcN) hF' hsm' hL hϑ
  refine ⟨w1 + w2, b1 + b2, not_spans_of_mem_support_add X b1 b2 hb1 hb2, fun F hF => ?_⟩
  rw [e1 F hF, e2 F hF, vectorChainBoundary_add, vectorChainEval_add, vectorChainEval_add]
  ring

end ArtinGaloisProofs.LabelHadamardSplit
