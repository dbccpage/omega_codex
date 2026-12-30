import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.LayerExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.BaseCase

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
  (S : Set (HPlace K F))

theorem frattiniLayerField_mono {t j : ℕ} (h : t ≤ j) : FrattiniLayerField K F E l t S ≤ FrattiniLayerField K F E l j S := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (frattiniLayerField_le_succ K F E l _ S)

theorem finiteDimensional_frattiniLayerField_of_le {t j : ℕ} (h : t ≤ j) (hf : FiniteDimensional F (FrattiniLayerField K F E l j S)) :
    FiniteDimensional F (FrattiniLayerField K F E l t S) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion (frattiniLayerField_mono K F E l S h)).toLinearMap
    (IntermediateField.inclusion (frattiniLayerField_mono K F E l S h)).injective

theorem succ_ge (t : ℕ) (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l t S)
    (hf : FiniteDimensional F (FrattiniLayerField K F E l (t + 1) S)) :
    layerDegree₂ K F E l t S y ≤ layerDegree₂ K F E l (t + 1) S y := by
  rw [layerDegree_succ_eq_finrank_mul K F E l t S y hy]
  haveI := (finrank_frattiniLayerSuccExtension_le K F E l t S hf).1
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

theorem layerDegree_succ_le_mul (t B : ℕ) (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l t S)
    (hf : FiniteDimensional F (FrattiniLayerField K F E l (t + 1) S)) (hB : Module.finrank F (FrattiniLayerField K F E l (t + 1) S) ≤ B) :
    layerDegree₂ K F E l (t + 1) S y ≤ B * layerDegree₂ K F E l t S y := by
  rw [layerDegree_succ_eq_finrank_mul K F E l t S y hy]
  exact Nat.mul_le_mul_right _ ((finrank_frattiniLayerSuccExtension_le K F E l t S hf).2.trans hB)

theorem layerDegree_le_layerDegree_add (t : ℕ) (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l t S) :
    ∀ r, FiniteDimensional F (FrattiniLayerField K F E l (t + r) S) → layerDegree₂ K F E l t S y ≤ layerDegree₂ K F E l (t + r) S y
  | 0, _ => le_rfl
  | r + 1, hf => by
    have hf' : FiniteDimensional F (FrattiniLayerField K F E l (t + r) S) := finiteDimensional_frattiniLayerField_of_le K F E l S (by omega) hf
    exact (layerDegree_le_layerDegree_add t y hy r hf').trans
      (succ_ge K F E l S (t + r) y (frattiniLayerField_mono K F E l S (by omega) hy) hf)

theorem mdeg_add_le_pow_mul_mdeg (t B : ℕ) (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l t S) :
    ∀ r, (∀ u, t < u → u ≤ t + r → FiniteDimensional F (FrattiniLayerField K F E l u S) ∧
      Module.finrank F (FrattiniLayerField K F E l u S) ≤ B) →
      layerDegree₂ K F E l (t + r) S y ≤ B ^ r * layerDegree₂ K F E l t S y
  | 0, _ => by simp
  | r + 1, hB => by
    have ih := mdeg_add_le_pow_mul_mdeg t B y hy r (fun u h1 h2 => hB u h1 (by omega))
    obtain ⟨hf, hb⟩ := hB (t + r + 1) (by omega) le_rfl
    have := layerDegree_succ_le_mul K F E l S (t + r) B y (frattiniLayerField_mono K F E l S (by omega) hy) hf hb
    calc layerDegree₂ K F E l (t + (r + 1)) S y = layerDegree₂ K F E l (t + r + 1) S y := rfl
      _ ≤ B * layerDegree₂ K F E l (t + r) S y := this
      _ ≤ B * (B ^ r * layerDegree₂ K F E l t S y) := Nat.mul_le_mul_left _ ih
      _ = B ^ (r + 1) * layerDegree₂ K F E l t S y := by ring

theorem algEquiv_eq_one_of_fixes_layer_generators (j : ℕ) {R : ℕ → ℕ} (ys : ∀ t, Fin (R t) → twT K F E l S)
    (hgen : ∀ t, t < j → FrattiniLayerField K F E l (t + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l t S : Set (twT K F E l S)) ∪ Set.range (ys t)))
    (σ : FrattiniLayerField K F E l j S ≃ₐ[F] FrattiniLayerField K F E l j S)
    (hσ : ∀ t, t < j → ∀ u (h : ys t u ∈ FrattiniLayerField K F E l j S), σ ⟨ys t u, h⟩ = ⟨ys t u, h⟩) : σ = 1 := by
  have key : ∀ t (htj : t ≤ j) (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l t S),
      σ ⟨y, frattiniLayerField_mono K F E l S htj hy⟩ = ⟨y, frattiniLayerField_mono K F E l S htj hy⟩ := by
    intro t
    induction t with
    | zero =>
      intro htj y hy
      have hy' := hy
      rw [frattiniLayerField_zero] at hy'
      obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.mp hy'
      have e : (⟨algebraMap F (twT K F E l S) f, frattiniLayerField_mono K F E l S htj hy⟩ : FrattiniLayerField K F E l j S) =
          algebraMap F (FrattiniLayerField K F E l j S) f := rfl
      rw [e, AlgEquiv.commutes]
    | succ t ih =>
      intro htj
      have hle : FrattiniLayerField K F E l (t + 1) S ≤ FrattiniLayerField K F E l j S := frattiniLayerField_mono K F E l S htj
      let φ1 : FrattiniLayerField K F E l (t + 1) S →ₐ[F] FrattiniLayerField K F E l j S :=
        (σ : FrattiniLayerField K F E l j S →ₐ[F] FrattiniLayerField K F E l j S).comp (IntermediateField.inclusion hle)
      let φ2 : FrattiniLayerField K F E l (t + 1) S →ₐ[F] FrattiniLayerField K F E l j S := IntermediateField.inclusion hle
      have hφ : φ1 = φ2 := by
        refine IntermediateField.algHom_ext_of_eq_adjoin F (hgen t (by omega)) ?_
        rintro x (hx | ⟨u, rfl⟩)
        · exact ih (by omega) x hx
        · exact hσ t (by omega) u _
      intro y hy
      exact congrArg (fun φ => φ ⟨y, hy⟩) hφ
  apply AlgEquiv.ext
  intro z
  exact key j le_rfl z.1 z.2

end UltralimitFunctionField
end G
end PadicSections
