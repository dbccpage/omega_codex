import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.GaloisCorrectionKey

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem exists_algEquiv_of_aeval_minpoly_eq_zero {F M : Type} [Field F] [Field M] [Algebra F M] [Normal F M]
    (z w : M) (hw : aeval w (minpoly F z) = 0) : ∃ g : M ≃ₐ[F] M, g z = w := by
  haveI : Algebra.IsAlgebraic F M := Normal.toIsAlgebraic
  have hz : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hmem : w ∈ (minpoly F z).aroots M := by
    rw [mem_aroots]; exact ⟨minpoly.ne_zero hz, hw⟩
  let φ : F⟮z⟯ →ₐ[F] M := (IntermediateField.algHomAdjoinIntegralEquiv F hz).symm ⟨w, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen F z) = w :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hz ⟨w, hmem⟩
  let ψ : M →ₐ[F] M := φ.liftNormal M
  refine ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), ?_⟩
  change ψ z = w
  have := AlgHom.liftNormal_commutes φ M (IntermediateField.AdjoinSimple.gen F z)
  simpa [hφ] using this

theorem exists_finite_detects_fixingSubgroup {F M : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    [CompactSpace (M ≃ₐ[F] M)] (W : ValuationSubring M)
    (hW : ∀ σ : M ≃ₐ[F] M, (∀ a, σ a ∈ W ↔ a ∈ W) → σ = 1)
    (N : IntermediateField F M) [FiniteDimensional F N] :
    ∃ Y : Finset M, ∀ σ : M ≃ₐ[F] M, (∀ m ∈ Y, σ m ∈ W ↔ m ∈ W) → σ ∈ N.fixingSubgroup := by
  classical
  let C : Set (M ≃ₐ[F] M) := (N.fixingSubgroup : Set (M ≃ₐ[F] M))ᶜ
  have hC : IsCompact C := N.fixingSubgroup_isOpen.isClosed_compl.isCompact
  have hO : ∀ m : M, IsOpen {σ : M ≃ₐ[F] M | ¬ (σ m ∈ W ↔ m ∈ W)} := by
    intro m
    rw [isOpen_iff_forall_mem_open]
    intro σ hσ
    haveI : FiniteDimensional F F⟮m⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral m)
    refine ⟨(fun ρ => σ⁻¹ * ρ) ⁻¹' ((F⟮m⟯).fixingSubgroup : Set (M ≃ₐ[F] M)), ?_, ?_, ?_⟩
    · intro ρ hρ
      have h1 : (σ⁻¹ * ρ) m = m := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ m
        (IntermediateField.mem_adjoin_simple_self F m)
      rw [AlgEquiv.mul_apply] at h1
      have h1' : σ.symm (ρ m) = m := h1
      have h2 : ρ m = σ m := by
        calc ρ m = σ (σ.symm (ρ m)) := (AlgEquiv.apply_symm_apply σ _).symm
          _ = σ m := by rw [h1']
      show ¬ (ρ m ∈ W ↔ m ∈ W)
      rw [h2]; exact hσ
    · exact (F⟮m⟯.fixingSubgroup_isOpen).preimage (continuous_const_mul _)
    · show σ⁻¹ * σ ∈ (F⟮m⟯).fixingSubgroup
      rw [inv_mul_cancel]; exact Subgroup.one_mem _
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun m : M => {σ : M ≃ₐ[F] M | ¬ (σ m ∈ W ↔ m ∈ W)}) hO (by
      intro σ hσ
      have hne : σ ≠ 1 := fun h => hσ (by rw [h]; exact Subgroup.one_mem _)
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hno
      exact hne (hW σ hno))
  refine ⟨t, fun σ hσ => ?_⟩
  by_contra hn
  have := ht (show σ ∈ C from hn)
  simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
  obtain ⟨m, hm, hm'⟩ := this
  exact hm' (hσ m hm)

end G
end PadicSections
