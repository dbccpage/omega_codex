import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerStatements
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open B GrdNineDGlue

namespace DecompositionActionOnReductions

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem red_eq (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a b : W) :
    grdOneRed W a = grdOneRed W b ↔
      W.valuation ((a : twT k₁ L A l (Set.range S)) - b) < 1 := by
  unfold grdOneRed
  rw [(algebraMap (IsLocalRing.ResidueField W) _).injective.eq_iff, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem red_add (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a b : W) :
    grdOneRed W (a + b) = grdOneRed W a + grdOneRed W b := by
  unfold grdOneRed; rw [map_add, map_add]

theorem red_mul (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a b : W) :
    grdOneRed W (a * b) = grdOneRed W a * grdOneRed W b := by
  unfold grdOneRed; rw [map_mul, map_mul]

theorem lt_stab {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) {x : twT k₁ L A l (Set.range S)} (hx : W.valuation x < 1) :
    W.valuation (σ x) < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  refine lt_of_inv_not_mem ?_
  intro hi
  have : x⁻¹ ∈ W := by
    have := (hSt σ x⁻¹).1
    rw [map_inv₀] at this
    exact this hi
  exact inv_not_mem_of_lt h0 hx this

def sW {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) : W :=
  ⟨σ a, (hSt σ a).2 a.2⟩

theorem reduction_galoisAction_congr {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) {a b : W} (h : grdOneRed W a = grdOneRed W b) :
    grdOneRed W (sW hSt σ a) = grdOneRed W (sW hSt σ b) := by
  rw [red_eq] at h ⊢
  have := lt_stab hSt σ h
  rw [map_sub] at this
  exact this

theorem sW_map_add {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a b : W) : sW hSt σ (a + b) = sW hSt σ a + sW hSt σ b :=
  Subtype.ext (map_add σ _ _)

theorem stableValuationGaloisAction_mul {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a b : W) : sW hSt σ (a * b) = sW hSt σ a * sW hSt σ b :=
  Subtype.ext (map_mul σ _ _)

theorem sW_mul_apply_eq_comp {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hSt : IsGaloisStableTowerValuation W)
    (σ τ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) : sW hSt (σ * τ) a = sW hSt σ (sW hSt τ a) :=
  rfl

end DecompositionActionOnReductions

end G
end PadicSections
