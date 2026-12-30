import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces

open Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.Commutation
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem main : DistinctPlacesCommute := by
  intro k _ _ 𝕜 _ ι _ A n i j hij x y
  classical
  have hz : ∀ (i j : ι), i ≠ j → ∀ a b : 𝕜, A.s i a * A.s j b = 0 := by
    intro i j hij a b
    show A.E.symm (Pi.single i a) * A.E.symm (Pi.single j b) = 0
    rw [← map_mul]
    have : (Pi.single i a : ι → 𝕜) * Pi.single j b = 0 := by
      funext l
      by_cases h : l = i
      · subst h; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne h]
    rw [this, map_zero]
  have hm : ∀ (i j : ι), i ≠ j → ∀ P Q : Matrix (Fin n) (Fin n) 𝕜, P.map (A.s i) * Q.map (A.s j) = 0 := by
    intro i j hij P Q
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => hz i j hij _ _
  have hc : (A.infinitePlaceEmbedding₃ i x : GL (Fin n) (RankinSelbergDefinitions.EE k)) * A.infinitePlaceEmbedding₃ j y = A.infinitePlaceEmbedding₃ j y * A.infinitePlaceEmbedding₃ i x := by
    apply Units.ext
    show (1 + (x.val - 1).map (A.s i)) * (1 + (y.val - 1).map (A.s j)) = (1 + (y.val - 1).map (A.s j)) * (1 + (x.val - 1).map (A.s i))
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hm i j hij, hm j i (Ne.symm hij)]
    simp only [one_mul, mul_one, add_zero]
    abel
  show jE (A.infinitePlaceEmbedding₃ i x) * jE (A.infinitePlaceEmbedding₃ j y) = jE (A.infinitePlaceEmbedding₃ j y) * jE (A.infinitePlaceEmbedding₃ i x)
  rw [← map_mul, hc, map_mul]

end GeneralLinearForms.Proofs₂.Commutation
