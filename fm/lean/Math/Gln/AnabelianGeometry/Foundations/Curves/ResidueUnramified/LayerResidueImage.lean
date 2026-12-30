import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.StabilizerDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerReduction_add {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (a b : W) : grdOneRed W (a + b) = grdOneRed W a + grdOneRed W b := by
  unfold grdOneRed; rw [map_add, map_add]

theorem towerReduction_mul {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (a b : W) : grdOneRed W (a * b) = grdOneRed W a * grdOneRed W b := by
  unfold grdOneRed; rw [map_mul, map_mul]

theorem exists_reduction_eq_of_mem_layerResidueField {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
    (hA : ∀ x, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) x = baseResidueToAlgebraicClosure W x)
    (b : AlgebraicClosure (IsLocalRing.ResidueField W)) (hb : b ∈ layerResidueField W N) :
    ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ grdOneRed W a = b := by
  unfold layerResidueField at hb
  refine IntermediateField.adjoin_induction
    (p := fun z _ => ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ grdOneRed W a = z)
    (mem := fun z hz => hz) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (h := hb)
  · intro x
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨⟨algebraMap L (twT k₁ L A l (Set.range S)) w, w.2⟩, N.algebraMap_mem w, ?_⟩
    rw [hA]
    unfold grdOneRed baseResidueToAlgebraicClosure grdOneLM grdOneResHom
    rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue]
    rfl
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, N.add_mem ha hb, towerReduction_add W a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    by_cases h0 : IsLocalRing.residue W a = 0
    · refine ⟨0, N.zero_mem, ?_⟩
      have : grdOneRed W a = 0 := by unfold grdOneRed; rw [h0, map_zero]
      rw [this, inv_zero]
      unfold grdOneRed; rw [map_zero, map_zero]
    · have hu : IsUnit a := by
        rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
        exact h0
      obtain ⟨u, hu⟩ := hu
      refine ⟨(u⁻¹ : Wˣ), ?_, ?_⟩
      · have h1 : ((u⁻¹ : Wˣ) : W) * a = 1 := by rw [← hu]; exact u.inv_mul
        have h2 : ((((u⁻¹ : Wˣ) : W)) : twT k₁ L A l (Set.range S)) = (a : twT k₁ L A l (Set.range S))⁻¹ := by
          have := congrArg (fun z : W => (z : twT k₁ L A l (Set.range S))) h1
          simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
          exact eq_inv_of_mul_eq_one_left this
        rw [h2]
        exact N.inv_mem ha
      · have h1 : ((u⁻¹ : Wˣ) : W) * a = 1 := by rw [← hu]; exact u.inv_mul
        have h3 : grdOneRed W ((u⁻¹ : Wˣ) : W) * grdOneRed W a = 1 := by
          rw [← towerReduction_mul, h1]
          unfold grdOneRed; rw [map_one, map_one]
        exact eq_inv_of_mul_eq_one_left h3
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, N.mul_mem ha hb, towerReduction_mul W a b⟩

end G
end PadicSections
