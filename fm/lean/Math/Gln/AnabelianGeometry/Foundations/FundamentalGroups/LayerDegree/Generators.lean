import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.InvariantDegree

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
  (S : Set (HPlace K F)) (j : ℕ)

theorem generator_mem_frattiniLayerField {Nt : ℕ → ℕ} (ys : ∀ t, Fin (Nt t) → twT K F E l S)
    (hgen : ∀ t, t < j → FrattiniLayerField K F E l (t + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l t S : Set (twT K F E l S)) ∪ Set.range (ys t)))
    (a : Σ t : Fin j, Fin (Nt t)) : ys a.1 a.2 ∈ FrattiniLayerField K F E l j S := by
  have h1 : ys a.1 a.2 ∈ FrattiniLayerField K F E l (a.1 + 1) S := by
    rw [hgen a.1 a.1.2]
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a.2, rfl⟩)
  exact frattiniLayerField_mono K F E l S (by omega) h1

def LayerGeneratorInClosure {Nt : ℕ → ℕ} (ys : ∀ t, Fin (Nt t) → twT K F E l S)
    (hgen : ∀ t, t < j → FrattiniLayerField K F E l (t + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l t S : Set (twT K F E l S)) ∪ Set.range (ys t)))
    (a : Σ t : Fin j, Fin (Nt t)) : LayerInClosure K F E l S j :=
  LayerEquivInClosure K F E l S j ⟨ys a.1 a.2, generator_mem_frattiniLayerField K F E l S j ys hgen a⟩

theorem layerDegreeOnClosure_generator_le {Nt : ℕ → ℕ} (B : ℕ) (ys : ∀ t, Fin (Nt t) → twT K F E l S)
    (hgen : ∀ t, t < j → FrattiniLayerField K F E l (t + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l t S : Set (twT K F E l S)) ∪ Set.range (ys t)))
    (hdeg : ∀ t, t < j → ∀ u, layerDegree₂ K F E l (t + 1) S (ys t u) ≤ Nt t)
    (hB : ∀ u, u ≤ j → FiniteDimensional F (FrattiniLayerField K F E l u S) ∧ Module.finrank F (FrattiniLayerField K F E l u S) ≤ B)
    (a : Σ t : Fin j, Fin (Nt t)) :
    LayerDegreeOnClosure K F E l S j (LayerGeneratorInClosure K F E l S j ys hgen a : E) ≤
      B ^ j * ∑ t ∈ Finset.range j, Nt t := by
  obtain ⟨⟨t, ht⟩, u⟩ := a
  rw [show (LayerGeneratorInClosure K F E l S j ys hgen ⟨⟨t, ht⟩, u⟩ : E) = ((ys t u : twT K F E l S) : E) from rfl,
    layerDegreeOnClosure_coe]
  have hB1 : 1 ≤ B := by
    obtain ⟨hf, hb⟩ := hB 0 (Nat.zero_le _)
    exact (Module.finrank_pos).trans_le hb
  have hy : ys t u ∈ FrattiniLayerField K F E l (t + 1) S := by
    rw [hgen t ht]; exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨u, rfl⟩)
  obtain ⟨r, hr⟩ : ∃ r, j = t + 1 + r := ⟨j - (t + 1), by omega⟩
  have h1 := mdeg_add_le_pow_mul_mdeg K F E l S (t + 1) B (ys t u) hy r (fun v h1 h2 => hB v (by omega))
  rw [← hr] at h1
  have h2 : B ^ r ≤ B ^ j := Nat.pow_le_pow_right hB1 (by omega)
  have h3 : Nt t ≤ ∑ t ∈ Finset.range j, Nt t :=
    Finset.single_le_sum (f := Nt) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
  calc layerDegree₂ K F E l j S (ys t u) ≤ B ^ r * layerDegree₂ K F E l (t + 1) S (ys t u) := h1
    _ ≤ B ^ j * ∑ t ∈ Finset.range j, Nt t := Nat.mul_le_mul h2 ((hdeg t ht u).trans h3)

theorem eq_one_of_fixes_layerGeneratorInClosure {Nt : ℕ → ℕ} (ys : ∀ t, Fin (Nt t) → twT K F E l S)
    (hgen : ∀ t, t < j → FrattiniLayerField K F E l (t + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l t S : Set (twT K F E l S)) ∪ Set.range (ys t)))
    (σ : LayerInClosure K F E l S j ≃ₐ[F] LayerInClosure K F E l S j)
    (hσ : ∀ a, σ (LayerGeneratorInClosure K F E l S j ys hgen a) = LayerGeneratorInClosure K F E l S j ys hgen a) : σ = 1 := by
  let e := LayerEquivInClosure K F E l S j
  let τ : FrattiniLayerField K F E l j S ≃ₐ[F] FrattiniLayerField K F E l j S := (e.trans σ).trans e.symm
  have hτ : τ = 1 := by
    refine algEquiv_eq_one_of_fixes_layer_generators K F E l S j ys hgen τ ?_
    intro t ht u h
    have := hσ ⟨⟨t, ht⟩, u⟩
    show e.symm (σ (e ⟨ys t u, h⟩)) = ⟨ys t u, h⟩
    rw [e.symm_apply_eq]
    exact this
  apply AlgEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  have := congrArg (fun φ : FrattiniLayerField K F E l j S ≃ₐ[F] FrattiniLayerField K F E l j S => e (φ z)) hτ
  simp only [τ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] at this
  exact this

end UltralimitFunctionField
end G
end PadicSections
