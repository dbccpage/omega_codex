import Gln.ForMathlib.CatZeroCone.FiniteSum
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner

open CatZeroCone EuclideanCone RealFiltration ValuedModule MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace RankModule

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inner_indicator_add_le {X : RealFiltration (M.Sub ι)} {Y : RealFiltration (M.Sub κ)}
    {S : M.Sub ι} {t : Matrix κ ι R} (le : ∀ a, (S ⊓ X.step a).map t ≤ Y.step a) (T : M.Sub κ) :
    ⟪indicator S, X⟫ + ⟪indicator T, Y⟫ ≤
      ⟪indicator (S.infComap t T), X⟫ + ⟪indicator (S.map t ⊔ T), Y⟫ := by
  simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_add,
    integrable_layerCakeIntegrand_val_inf]
  have integrable (S T) :=
    (X.integrable_layerCakeIntegrand_val_inf S).add (Y.integrable_layerCakeIntegrand_val_inf T)
  refine integral_mono (integrable ..) (integrable ..) fun a => ?_
  have kernel_le : (S ⊓ X.step a).infComap t (T ⊓ Y.step a) ≤ S.infComap t T ⊓ X.step a :=
    le_inf (Sub.infComap_mono inf_le_left inf_le_left)
      ((Sub.infComap_le_left ..).trans inf_le_right)
  have image_le : (S ⊓ X.step a).map t ⊔ T ⊓ Y.step a ≤ (S.map t ⊔ T) ⊓ Y.step a :=
    le_inf (sup_le_sup (Sub.map_mono t inf_le_left) inf_le_left) (sup_le (le a) inf_le_right)
  simp only [MetricLattice.layerCakeIntegrand, val_eq_dim]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;> linarith [dim_infComap S t T,
    dim_infComap (S ⊓ X.step a) t (T ⊓ Y.step a), dim_mono kernel_le, dim_mono image_le]

end RankModule
