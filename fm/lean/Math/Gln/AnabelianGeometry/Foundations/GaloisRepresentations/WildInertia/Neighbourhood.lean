import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.KrullIntersection

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

open scoped Topology

theorem padicInt_smul_eq_coe_smul (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (z : ℤ_[l]) (e : E) : z • e = (z : ℚ_[l]) • e := by
  rw [Algebra.smul_def, Algebra.smul_def]; rfl

theorem divisible_by_pow_mem_nhds_zero (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (k : ℕ) :
    {x : E | IsPadicIntIntegral l (x / (l : E) ^ k)} ∈ 𝓝 (0 : E) := by
  classical
  have := isScalarTower_padicInt_padic l E
  set b := Module.finBasis ℚ_[l] E
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ_[l] ℚ_[l] (Finset.univ.image fun i => b i)
  have hyb : ∀ i, IsIntegral ℤ_[l] (y • b i) := fun i =>
    hy _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  set r : ℝ := ‖(y : ℚ_[l])‖ * ‖(l : ℚ_[l]) ^ k‖ with hr
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hy0' : (y : ℚ_[l]) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hrpos : 0 < r := mul_pos (norm_pos_iff.2 hy0') (norm_pos_iff.2 (pow_ne_zero _ hl0))
  have hU : ∀ i, {x : E | ‖b.coord i x‖ ≤ r} ∈ 𝓝 (0 : E) := by
    intro i
    have hc : Continuous (b.coord i) := IsModuleTopology.continuous_of_linearMap (b.coord i)
    have ho : IsOpen {x : E | ‖b.coord i x‖ ≤ r} := by
      have := (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[l]) hrpos.ne').preimage hc
      simpa [Metric.closedBall, dist_zero_right] using this
    exact ho.mem_nhds (by simp [hrpos.le])
  refine Filter.mem_of_superset (Filter.iInter_mem.2 hU) ?_
  intro x hx
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
  simp only [Set.mem_ofPred_eq]
  rw [isPadicIntIntegral_iff_isIntegral]
  set q : Fin (Module.finrank ℚ_[l] E) → ℚ_[l] := fun i => b.repr x i / ((l : ℚ_[l]) ^ k * y)
  have hq : ∀ i, ‖q i‖ ≤ 1 := by
    intro i
    have := hx i
    simp only [Module.Basis.coord_apply] at this
    simp only [q, norm_div, norm_mul]
    rw [div_le_one (by rw [← norm_mul]; exact norm_pos_iff.2 (mul_ne_zero (pow_ne_zero _ hl0) hy0'))]
    linarith [mul_comm ‖(y : ℚ_[l])‖ ‖(l : ℚ_[l]) ^ k‖]
  let z : Fin (Module.finrank ℚ_[l] E) → ℤ_[l] := fun i => ⟨q i, hq i⟩
  have hx' : x / (l : E) ^ k = ∑ i, z i • (y • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInt_smul_eq_coe_smul, padicInt_smul_eq_coe_smul, smul_smul]
    change _ = (q i * (y : ℚ_[l])) • b i
    simp only [q]
    rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_cancel_right₀ hy0', ← div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, Algebra.smul_def, Algebra.smul_def, mul_assoc]
    rw [map_mul, map_inv₀, map_pow, map_natCast]; ring
  rw [hx']
  exact IsIntegral.sum _ fun i _ => (hyb i).smul _

end G
end PadicSections
