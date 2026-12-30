import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.IntegralTransport

noncomputable section

open Classical Polynomial

namespace PadicSections.G.PolynomialSubringFractions

open PadicSections.G.GradedPolynomialSubring PadicSections.G.PolynomialSubringIntegrality

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

instance faithful_PS {r : ℕ} (ye : Fin (r + 1) → E1) :
    FaithfulSMul (PS E1 ye) (FractionRing E1[X]) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  have h1 : Function.Injective (algebraMap E1[X] (FractionRing E1[X])) :=
    IsFractionRing.injective _ _
  have h2 : Function.Injective (PS E1 ye).val := Subtype.val_injective
  exact h1.comp h2

theorem range_lift {r : ℕ} (ye : Fin (r + 1) → E1) :
    letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
    ∀ s ∈ PS E1 ye, algebraMap E1[X] (FractionRing E1[X]) s ∈
      (algebraMap (FractionRing (PS E1 ye)) (FractionRing E1[X])).fieldRange := by
  letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
  have := FractionRing.isScalarTower_liftAlgebra (PS E1 ye) (FractionRing E1[X])
  intro s hs
  refine ⟨algebraMap (PS E1 ye) (FractionRing (PS E1 ye)) ⟨s, hs⟩, ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  rfl

theorem c_div_mem {r : ℕ} (ye : Fin (r + 1) → E1) (hy0 : ye 0 = 1)
    (hE0 : IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)) ≤ E1) (l : Ω)
    (hl : l ∈ IntermediateField.adjoin F (Set.range fun i => (ye i : Ω))) :
    letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
    algebraMap E1[X] (FractionRing E1[X]) (C (⟨l, hE0 hl⟩ : E1)) ∈
      (algebraMap (FractionRing (PS E1 ye)) (FractionRing E1[X])).fieldRange := by
  letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
  set j := algebraMap E1[X] (FractionRing E1[X])
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hPS := range_lift E1 ye
  have hX : j X ∈ (algebraMap (FractionRing (PS E1 ye)) (FractionRing E1[X])).fieldRange :=
    hPS X (X_mem_monomialSubalgebra E1 ye hy0)
  have hjX : j X ≠ 0 := by
    intro h0; apply X_ne_zero (R := E1); exact hj (h0.trans (map_zero j).symm)
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.1 hl
  obtain ⟨haE, D, hD⟩ := exists_C_mul_X_pow_mem_monomialSubalgebra E1 ye hy0 a ha
  obtain ⟨hbE, D', hD'⟩ := exists_C_mul_X_pow_mem_monomialSubalgebra E1 ye hy0 b hb
  subst hab
  by_cases hb0 : b = 0
  · have : (⟨a / b, hE0 hl⟩ : E1) = 0 := by ext; simp [hb0]
    rw [this, map_zero, map_zero]; exact zero_mem _
  have hCb : (C (⟨b, hbE⟩ : E1) : E1[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; intro h0; apply hb0; exact congrArg Subtype.val h0
  have hjb : j (C (⟨b, hbE⟩ : E1)) ≠ 0 := by
    intro h0; apply hCb; exact hj (h0.trans (map_zero j).symm)
  have e1 : j (C (⟨a / b, hE0 hl⟩ : E1)) * j (C (⟨b, hbE⟩ : E1)) = j (C (⟨a, haE⟩ : E1)) := by
    rw [← map_mul, ← map_mul]
    congr 2
    ext
    simp [div_mul_cancel₀ _ hb0]
  have key : j (C (⟨a / b, hE0 hl⟩ : E1)) =
      j (C (⟨a, haE⟩ : E1) * X ^ D) * j X ^ D' / (j (C (⟨b, hbE⟩ : E1) * X ^ D') * j X ^ D) := by
    rw [eq_div_iff (by simp only [map_mul, map_pow]; exact mul_ne_zero (mul_ne_zero hjb
      (pow_ne_zero _ hjX)) (pow_ne_zero _ hjX))]
    simp only [map_mul, map_pow]
    calc j (C (⟨a / b, hE0 hl⟩ : E1)) * (j (C (⟨b, hbE⟩ : E1)) * j X ^ D' * j X ^ D)
        = (j (C (⟨a / b, hE0 hl⟩ : E1)) * j (C (⟨b, hbE⟩ : E1))) * (j X ^ D' * j X ^ D) := by ring
      _ = j (C (⟨a, haE⟩ : E1)) * j X ^ D * j X ^ D' := by rw [e1]; ring
  rw [key]
  exact div_mem (mul_mem (hPS _ hD) (pow_mem hX D')) (mul_mem (hPS _ hD') (pow_mem hX D))

end PadicSections.G.PolynomialSubringFractions
