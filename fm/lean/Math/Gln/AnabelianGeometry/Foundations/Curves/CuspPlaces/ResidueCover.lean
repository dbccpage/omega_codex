import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerDefs
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.DirectedLayers

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))

theorem layerResidueSet_mono {N N' : IntermediateField L (twT k₁ L A l (Set.range S))} (h : N ≤ N') :
    layerResidueSet W N ⊆ layerResidueSet W N' := by
  rintro _ ⟨a, ha, rfl⟩; exact ⟨a, h ha, rfl⟩

variable (N : IntermediateField L (twT k₁ L A l (Set.range S)))

theorem layerResidueSet_zero : (0 : IsLocalRing.ResidueField W) ∈ layerResidueSet W N :=
  ⟨0, N.zero_mem, map_zero _⟩

theorem layerResidueSet_one : (1 : IsLocalRing.ResidueField W) ∈ layerResidueSet W N :=
  ⟨1, N.one_mem, map_one _⟩

theorem layerResidueSet_add {x y : IsLocalRing.ResidueField W} (hx : x ∈ layerResidueSet W N)
    (hy : y ∈ layerResidueSet W N) : x + y ∈ layerResidueSet W N := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, N.add_mem ha hb, map_add _ _ _⟩

theorem layerResidueSet_mul {x y : IsLocalRing.ResidueField W} (hx : x ∈ layerResidueSet W N)
    (hy : y ∈ layerResidueSet W N) : x * y ∈ layerResidueSet W N := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, N.mul_mem ha hb, map_mul _ _ _⟩

theorem layerResidueSet_neg {x : IsLocalRing.ResidueField W} (hx : x ∈ layerResidueSet W N) :
    -x ∈ layerResidueSet W N := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, N.neg_mem ha, map_neg _ _⟩

theorem layerResidueSet_inv {x : IsLocalRing.ResidueField W} (hx : x ∈ layerResidueSet W N) :
    x⁻¹ ∈ layerResidueSet W N := by
  obtain ⟨a, ha, rfl⟩ := hx
  by_cases h0 : IsLocalRing.residue W a = 0
  · rw [h0, inv_zero]; exact layerResidueSet_zero W N
  · have hu : IsUnit a := by
      by_contra hu
      exact h0 ((IsLocalRing.residue_eq_zero_iff a).2 ((IsLocalRing.mem_maximalIdeal a).2 hu))
    obtain ⟨u, rfl⟩ := hu
    refine ⟨((u⁻¹ : Wˣ) : W), ?_, ?_⟩
    · have e : (((u⁻¹ : Wˣ) : W) : twT k₁ L A l (Set.range S)) = ((u : W) : twT k₁ L A l (Set.range S))⁻¹ := by
        have h1 : ((u⁻¹ : Wˣ) : W) * (u : W) = 1 := u.inv_mul
        have h2 := congrArg (fun t : W => (t : twT k₁ L A l (Set.range S))) h1
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h2
        exact eq_inv_of_mul_eq_one_left h2
      rw [e]; exact N.inv_mem ha
    · rw [map_units_inv]

theorem layerResidueSet_LM (z : IsLocalRing.ResidueField (towerRingComapBase W)) :
    grdOneLM W z ∈ layerResidueSet W N := by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
  refine ⟨⟨algebraMap L _ (b : L), b.2⟩, N.algebraMap_mem _, ?_⟩
  rfl

theorem layerResidueSet_cover (x : IsLocalRing.ResidueField W) :
    ∃ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N ∧ x ∈ layerResidueSet W N := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨N, hN, ha⟩ := exists_layer_mem (a : twT k₁ L A l (Set.range S))
  exact ⟨N, hN, a, ha, rfl⟩

end G
end PadicSections
