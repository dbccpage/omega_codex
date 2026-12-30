import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.LayerStability

namespace PadicSections
namespace G
namespace FrattiniLayerGenerators

open B FrattiniLayerStability

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem exists_rootOfUnity_galois_apply_eq_mul {z : F} (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l)
    {j : ℕ} {σ : towerGaloisGroup₂ K F E l S} (hσ : σ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) {y : twT K F E l S}
    (hy : y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S) : ∃ u : F, u ^ l = 1 ∧ σ y = algebraMap F _ u * y := by
  have h := (IntermediateField.mem_fixedField_iff _ _).mp hy σ hσ
  obtain ⟨k, hk⟩ := root_scal hζ hl σ y (by rw [map_pow] at h ⊢; exact h)
  refine ⟨z ^ k, ?_, by rw [map_pow, hk]⟩
  have h1 : (algebraMap F (twT K F E l S) z) ^ l = 1 := hζ.pow_eq_one
  rw [← map_pow, ← map_one (algebraMap F (twT K F E l S))] at h1
  rw [← pow_mul, mul_comm, pow_mul, (algebraMap F (twT K F E l S)).injective h1, one_pow]

theorem gen_fix {z : F} (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l)
    (j : ℕ) (a : towerGaloisGroup₂ K F E l S)
    (ha : a ∈ ({x | ∃ y ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, x = y ^ l} ∪
      {x | ∃ a ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, ∃ c ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j,
        x = a * c * a⁻¹ * c⁻¹}))
    (y : twT K F E l S) (hy : y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S) : a y = y := by
  rcases ha with ⟨σ, hσ, rfl⟩ | ⟨a, ha, c, hc, rfl⟩
  · obtain ⟨u, hu, h⟩ := exists_rootOfUnity_galois_apply_eq_mul hζ hl hσ hy
    rw [pow_scal σ u y h l, ← map_pow, hu, map_one, one_mul]
  · obtain ⟨u1, -, h1⟩ := exists_rootOfUnity_galois_apply_eq_mul hζ hl ha hy
    obtain ⟨u2, -, h2⟩ := exists_rootOfUnity_galois_apply_eq_mul hζ hl hc hy
    obtain ⟨u3, -, h3⟩ := exists_rootOfUnity_galois_apply_eq_mul hζ hl (Subgroup.inv_mem _ ha) hy
    obtain ⟨u4, -, h4⟩ := exists_rootOfUnity_galois_apply_eq_mul hζ hl (Subgroup.inv_mem _ hc) hy
    have e1 : a (a⁻¹ y) = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have e2 : c (c⁻¹ y) = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [h3, map_mul, AlgEquiv.commutes, h1] at e1
    rw [h4, map_mul, AlgEquiv.commutes, h2] at e2
    simp only [AlgEquiv.mul_apply, map_mul, AlgEquiv.commutes, h1, h2, h3, h4]
    linear_combination (algebraMap F (twT K F E l S) u4 * algebraMap F (twT K F E l S) u2) * e1 + e2

theorem sup_dir {z : F} (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l)
    [IsGalois F (twT K F E l S)] (j : ℕ) :
    IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S} ≤
      UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S := by
  rw [IntermediateField.le_iff_le]
  show (Subgroup.normalClosure _).topologicalClosure ≤ _
  refine Subgroup.topologicalClosure_minimal _ ?_ (InfiniteGalois.fixingSubgroup_isClosed _)
  rw [← IntermediateField.le_iff_le, IntermediateField.adjoin_le_iff]
  intro y hy
  rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hle : Subgroup.normalClosure ({x | ∃ y ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, x = y ^ l} ∪
      {x | ∃ a ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, ∃ c ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j,
        x = a * c * a⁻¹ * c⁻¹}) ≤ MulAction.stabilizer (towerGaloisGroup₂ K F E l S) y := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hax
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    have hy' : (c⁻¹ y) ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S := by
      rw [← map_pow]; exact galois_apply_mem_frattiniLayer c⁻¹ _ hy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, gen_fix hζ hl j a ha _ hy', ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]
  have := hle hσ
  rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this

end FrattiniLayerGenerators
end G
end PadicSections
