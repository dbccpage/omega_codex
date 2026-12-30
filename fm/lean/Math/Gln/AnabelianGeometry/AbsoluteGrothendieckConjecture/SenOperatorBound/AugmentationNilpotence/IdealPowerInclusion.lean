import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.AbelianQuotientVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.PrimePowerDivisibility
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

theorem B_rid (p : ℕ) (N : Subgroup F) :
    (augmentationSpan N 1 ⊔ powMultiples p 1) * ⊤ ≤ augmentationSpan N 1 ⊔ powMultiples p 1 := by
  rw [Submodule.sup_mul]; exact sup_le_sup (G_rid N 1) (powerMultiples_mul_top p 1)

theorem augmentationSpan_sup_powMultiples_pow_le (p : ℕ) [Fact p.Prime] (N V : Subgroup F) [N.Normal] [V.Normal] (h m : ℕ)
    (s : Fin h → F) (hs : ∀ i, s i ∈ V) (hV : V ≤ Subgroup.closure (Set.range s) ⊔ N)
    (hc : ∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ N) (hpw : ∀ v ∈ V, v ^ p ^ m ∈ N)
    (n : ℕ) (hn : h * p ^ m + 1 ≤ n) :
    (augmentationSpan V 1 ⊔ powMultiples p 1) ^ n ≤ augmentationSpan N 1 ⊔ powMultiples p 1 := by
  refine (sup_pow_le_pow_sup_of_twoSided _ _ (powerMultiples_mul_top p 1) (top_mul_powerMultiples p 1) n).trans (sup_le ?_ le_sup_right)
  refine (augmentationSpan_one_pow_le V n).trans ?_
  rw [augmentationSpan, Submodule.span_le]
  rintro _ ⟨l, hl, hlen, g, rfl⟩
  have hP := mem_augmentationSpan_sup_of_quotientModPAlgHom_eq_zero p N _ (quotientModPAlgHom_augmentationProd_eq_zero p N V h m s hs hV hc hpw l hl (hlen ▸ hn))
  exact B_rid p N (Submodule.mul_mem_mul hP Submodule.mem_top)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
