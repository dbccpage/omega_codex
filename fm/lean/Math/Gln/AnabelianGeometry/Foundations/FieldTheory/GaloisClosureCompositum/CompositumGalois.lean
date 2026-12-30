import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.SeparableGenerators
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.AdjoinRootsGalois

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

theorem coe_mem_minpolyRootsSet₂ {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (x : K2) : ((x : K2) : Cl K') ∈ minpolyRootsSet K2 k y := by
  refine ⟨x, ?_⟩
  rw [IsRoot, eval_map, adjoinToClosure]
  show eval₂ (K2.val.toRingHom.comp (algebraMap (adjoin k {y}) K2)) (K2.val.toRingHom x) _ = 0
  rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

theorem compositumAdjoin_eq {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    (adjoin (adjoinBaseInClosure K2 y p n k3) (compositumGenerators K2 k y p n)).toSubfield =
      (galoisConstantCompositum K2 k y p n).toSubfield := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  set Bc := adjoinBaseInClosure K2 y p n k3
  set X := adjoin Bc (compositumGenerators K2 k y p n)
  have hKt : ∀ z : Cl K', z ∈ constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y →
      z ∈ (galoisConstantCompositum K2 k y p n).toSubfield := fun z hz => hz
  have hTX : compositumGenerators K2 k y p n ⊆ X := subset_adjoin Bc _
  apply le_antisymm
  · rw [adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro z (⟨b, rfl⟩ | hz)
    · apply hKt
      have hy : ((y : K2) : Cl K') ∈ constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y :=
        le_sup_left (a := constantExtensionInClosure K2 p n) (le_constantExtension K2 p n y.2)
      have hle : Bc ≤ (galoisConstantCompositum K2 k y p n).restrictScalars k3 := by
        rw [adjoin_le_iff, Set.singleton_subset_iff]
        exact hy
      exact hle b.2
    · apply hKt
      rcases hz with hz | hz
      · exact le_sup_right (a := constantExtensionInClosure K2 p n) (subset_adjoin K' _ hz)
      · apply le_sup_left (a := constantExtensionInClosure K2 p n)
        exact le_sup_right (a := K2) (subset_adjoin K' _ hz)
  · have hK' : ∀ c : K', algebraMap K' (Cl K') c ∈ X.toSubfield := fun c =>
      hTX (Or.inl (coe_mem_minpolyRootsSet₂ K2 k y (algebraMap K' K2 c)))
    let X' : IntermediateField K' (Cl K') := X.toSubfield.toIntermediateField hK'
    have h1 : K2 ≤ X' := fun z hz => hTX (Or.inl (coe_mem_minpolyRootsSet₂ K2 k y ⟨z, hz⟩))
    have h2 : adjoin K' {x : Cl K' | x ^ (p ^ n) = x} ≤ X' :=
      adjoin_le_iff.2 (fun z hz => hTX (Or.inr hz))
    have h3 : galoisClosureOverAdjoin K2 k y ≤ X' :=
      adjoin_le_iff.2 (fun z hz => hTX (Or.inl hz))
    have h4 : constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y ≤ X' :=
      sup_le (sup_le h1 h2) h3
    intro z hz
    exact h4 hz

theorem compositumAdjoin_gal {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) {p n : ℕ} (hk : Finite k) (hch : CharP k p) (hn : 1 ≤ n)
    (hsep : Algebra.IsSeparable (adjoin k {y}) K2) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    IsGalois (IntermediateField.adjoin k3
      {(algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y))}) (galoisConstantCompositum K2 k y p n) := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  set Bc := adjoinBaseInClosure K2 y p n k3
  set X := adjoin Bc (compositumGenerators K2 k y p n)
  haveI hX : IsGalois Bc X := isGalois_adjoin_of_rootSet_subset _
    (fun z hz => (compositumGenerators_separable K2 k y hk hch hn hsep k3 hF3 z hz).1)
    (fun z hz => (compositumGenerators_separable K2 k y hk hch hn hsep k3 hF3 z hz).2)
  have heq := compositumAdjoin_eq K2 k y p n k3
  let g : X ≃+* galoisConstantCompositum K2 k y p n := RingEquiv.subfieldCongr heq
  let ι : galoisConstantCompositum K2 k y p n →ₐ[k3] Cl K' :=
    (galoisConstantCompositum K2 k y p n).val.restrictScalars k3
  set B := IntermediateField.adjoin k3
      {(algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y))}
  have hB : B.map ι = Bc := by
    rw [adjoin_map, Set.image_singleton]; rfl
  let e : B ≃ₐ[k3] Bc := (equivMap B ι).trans (equivOfEq hB)
  refine IsGalois.of_equiv_equiv (f := e.symm.toRingEquiv) (g := g) ?_
  ext b
  have h1 := congrArg Subtype.val (e.apply_symm_apply b)
  exact h1

end KummerReductionSourceData
end G
end PadicSections
