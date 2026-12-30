import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction

namespace PadicSections
namespace G
namespace FrattiniLayerStability

open B

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem pow_mem_frattini_succ₂ {j : ℕ} {σ : towerGaloisGroup₂ K F E l S} (h : σ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) :
    σ ^ l ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l (j + 1) := by
  rw [FrattiniFrame.frattiniSeries₂]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Or.inl ⟨σ, h, rfl⟩))

theorem commutator_mem_frat_succ {j : ℕ} {a c : towerGaloisGroup₂ K F E l S} (ha : a ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)
    (hc : c ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) :
    a * c * a⁻¹ * c⁻¹ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l (j + 1) := by
  rw [FrattiniFrame.frattiniSeries₂]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Or.inr ⟨a, ha, c, hc, rfl⟩))

theorem isClosed_frattini_towerGaloisGroup (j : ℕ) : IsClosed (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j : Set (towerGaloisGroup₂ K F E l S)) := by
  cases j with
  | zero => rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | succ j => rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem frattini_succ_le_towerGaloisGroup (j : ℕ) :
    FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l (j + 1) ≤ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j := by
  conv_lhs => rw [FrattiniFrame.frattiniSeries₂]
  refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_frattini_towerGaloisGroup j)
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact Subgroup.pow_mem _ hy _
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc)

theorem fix_scal (σ : towerGaloisGroup₂ K F E l S) (z : F) (k : ℕ) (w : twT K F E l S) :
    σ (algebraMap F _ z ^ k * w) = algebraMap F _ z ^ k * σ w := by
  rw [map_mul, map_pow, AlgEquiv.commutes]

theorem root_scal {z : F} (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l)
    (σ : towerGaloisGroup₂ K F E l S) (y : twT K F E l S) (h : σ (y ^ l) = y ^ l) :
    ∃ k : ℕ, σ y = algebraMap F _ z ^ k * y := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hu : (σ y / y) ^ l = 1 := by
    rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hy)]
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hu
  exact ⟨k, by rw [hk, div_mul_cancel₀ _ hy]⟩

theorem pow_scal (σ : towerGaloisGroup₂ K F E l S) (u : F) (y : twT K F E l S) (h : σ y = algebraMap F _ u * y) :
    ∀ n : ℕ, (σ ^ n) y = algebraMap F _ u ^ n * y
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, AlgEquiv.mul_apply, h, map_mul, AlgEquiv.commutes, pow_scal σ u y h n]; ring

theorem galois_apply_mem_frattiniLayer {j : ℕ} (g : towerGaloisGroup₂ K F E l S) (w : twT K F E l S) (hw : w ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S) :
    g w ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S := by
  rw [IntermediateField.mem_fixedField_iff] at hw ⊢
  intro τ hτ
  have h1 := hw (g⁻¹ * τ * g⁻¹⁻¹) ((FrattiniFrame.frattiniSeries_normal _ l j).conj_mem τ hτ g⁻¹)
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
  have h2 := congrArg g h1
  rw [← AlgEquiv.mul_apply g g⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h2
  exact h2

end FrattiniLayerStability
end G
end PadicSections
