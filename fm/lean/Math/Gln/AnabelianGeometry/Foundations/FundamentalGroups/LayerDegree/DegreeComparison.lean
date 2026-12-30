import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.Generators
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Degree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem fdeg_le_mdeg_algebraMap (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S0 : Set (HPlace K F)) (hf : FiniteDimensional F (FrattiniLayerField K F E l j S0)) (f : F) :
    functionDegree₂ K F f ≤ layerDegree₂ K F E l j S0 (algebraMap F (twT K F E l S0) f) := by
  rw [← mdeg_zero_algebraMap_eq_fdeg K F E l S0 f]
  have hm : algebraMap F (twT K F E l S0) f ∈ FrattiniLayerField K F E l 0 S0 := by
    rw [frattiniLayerField_zero]; exact IntermediateField.algebraMap_mem _ f
  have h := layerDegree_le_layerDegree_add K F E l S0 0 _ hm j (by rw [Nat.zero_add]; exact hf)
  rwa [Nat.zero_add] at h

theorem ncard_range_fin_le {X : Type} {r : ℕ} (f : Fin r → X) : (Set.range f).ncard ≤ r := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

end UltralimitFunctionField
end G
end PadicSections
