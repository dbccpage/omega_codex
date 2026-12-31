import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]

theorem linearize_σ_of {A : Type} [CommGroup A] (χ : A →* κ) (X : ArtinAllFields.Tr.Space A) (n : ℕ) (i : Fin (n + 1))
    (y : X.V _⦋n⦌) :
    (((ArtinAllFields.Tr.linearize χ).obj X).σ i).hom (ArtinAllFields.Tr.TwistedCoefficientModule.of χ y) = ArtinAllFields.Tr.TwistedCoefficientModule.of χ (X.V.σ i y) :=
  ArtinAllFields.Tr.TwistedCoefficientModule.map_of χ _ (ArtinAllFields.Tr.face_smul (SimplexCategory.σ i).op) y

theorem degAbove_linearize {A : Type} [CommGroup A] (χ : A →* κ) {X : ArtinAllFields.Tr.Space A} (hX : ArtinAllFields.Tr.FinDim X) :
    DegAbove ((ArtinAllFields.Tr.linearize χ).obj X) := by
  obtain ⟨d, hd⟩ := hX
  refine ⟨d, fun n hn x => ?_⟩
  have key : ∀ s : X.V _⦋n + 1⦌, (ArtinAllFields.Tr.TwistedCoefficientModule.of χ s : ((ArtinAllFields.Tr.linearize χ).obj X) _⦋n + 1⦌) ∈
      ⨆ i : Fin (n + 1), LinearMap.range (((ArtinAllFields.Tr.linearize χ).obj X).σ i).hom := by
    intro s
    have hs : s ∈ X.V.degenerate (n + 1) := by
      rw [X.V.degenerate_eq_univ_of_hasDimensionLT d (n + 1) (by omega)]; trivial
    rw [SSet.degenerate_eq_iUnion_range_σ] at hs
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hs
    have hr : (ArtinAllFields.Tr.TwistedCoefficientModule.of χ s : ((ArtinAllFields.Tr.linearize χ).obj X) _⦋n + 1⦌) ∈
        LinearMap.range (((ArtinAllFields.Tr.linearize χ).obj X).σ i).hom := by
      refine ⟨ArtinAllFields.Tr.TwistedCoefficientModule.of χ y, ?_⟩
      rw [linearize_σ_of, hy]
    exact Submodule.mem_iSup_of_mem (R := κ) (M := ((ArtinAllFields.Tr.linearize χ).obj X) _⦋n + 1⦌) i hr
  change ArtinAllFields.Tr.TwistedCoefficientModule χ (X.V _⦋n + 1⦌) at x
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact add_mem hf hg
  | single s c =>
    have e : (Submodule.Quotient.mk (Finsupp.single s c) : ArtinAllFields.Tr.TwistedCoefficientModule χ (X.V _⦋n + 1⦌)) =
        c • ArtinAllFields.Tr.TwistedCoefficientModule.of χ s := by
      rw [ArtinAllFields.Tr.TwistedCoefficientModule.of, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
    rw [e]; exact Submodule.smul_mem _ _ (key s)

end ArtinAllFieldsProofs.SmithTheoryCounting
