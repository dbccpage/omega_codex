import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochMap
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem finrank_span_image_riemannRochSpace (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (D : HDiv k1 F1) [FiniteDimensional k1 (LSp D)] :
    FiniteDimensional KK (Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1))) ∧
      Module.finrank KK (Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1))) =
        Module.finrank k1 (LSp D) := by
  classical
  let bas := Module.finBasis k1 (LSp D)
  let v : Fin (Module.finrank k1 (LSp D)) → F := fun i => algebraMap F1 F (bas i)
  have hv : LinearIndependent KK v := linearIndependent_algebraMap_model hM _ (fun i => (bas i : F1))
    (bas.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _))
  have hW : Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1)) =
      Submodule.span KK (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have h1 : (⟨y, hy⟩ : LSp D) = ∑ i, bas.repr ⟨y, hy⟩ i • bas i := (bas.sum_repr _).symm
      have hy' : y = ∑ i, bas.repr ⟨y, hy⟩ i • (bas i : F1) := by
        have h2 := congrArg Subtype.val h1
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2
      rw [hy', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : algebraMap F1 F (bas.repr ⟨y, hy⟩ i • (bas i : F1)) =
          algebraMap k1 KK (bas.repr ⟨y, hy⟩ i) • v i := by
        simp only [v, Algebra.smul_def, map_mul]
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨bas i, (bas i).2, rfl⟩
  rw [hW]
  refine ⟨FiniteDimensional.span_of_finite KK (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_fin]

theorem deg_mapDomain_of_deg_eq_one (e : HPlace k1 F1 → HPlace KK F) (h1 : ∀ x : HPlace k1 F1, x.deg = 1)
    (h2 : ∀ V : HPlace KK F, V.deg = 1) (D : HDiv k1 F1) : HDiv.deg (D.mapDomain e) = D.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  simp [h1, h2]

theorem span_image_le_riemannRochSpace_mapDomain (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, UltralimitFunctionField.Over x (e x)) (D : HDiv k1 F1) :
    Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1)) ≤ LSp (D.mapDomain e) := by
  rw [Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  exact (PadicSections.V.CPMove_mem _ _).2 (inL_mapDomain_algebraMap hM e he D y ((PadicSections.V.CPMove_mem _ _).1 hy))

theorem inL_mono₄ {K E : Type} [Field K] [Field E] [Algebra K E] {D D' : HDiv K E}
    (hle : ∀ V, D V ≤ D' V) {f : E} (hf : InL D f) : InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  have h0 : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 (ne_zero_of_isUnif₁₁ ht)
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 h0) ht.1.le (neg_le_neg (hle V))

end G
end PadicSections
