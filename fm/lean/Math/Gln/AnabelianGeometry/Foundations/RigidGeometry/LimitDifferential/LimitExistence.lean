import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.LevelData
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

theorem eq_zero_of_norm_le_mul_inv_prime_pow {l : ℕ} [Fact l.Prime] {E : Type} [NormedAddCommGroup E] (t : E) (M : ℝ)
    (h : ∀ n : ℕ, ‖t‖ ≤ M * ((l : ℝ) ^ n)⁻¹) : t = 0 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ht : Tendsto (fun n : ℕ => M * ((l : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hl))
    simpa using this.const_mul M
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall h))

section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

def IsLogDerivLimit₂ (z : C.toCe.Z l) (a : K) : Prop :=
  ∀ n u x y, IsLevelDatum C z n u x y → ‖LaurentLogarithmicDerivative C x - a‖ ≤ ((l : ℝ) ^ n)⁻¹

theorem isLogDerivLimit_of_exists_levelDatum (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (a : K)
    (h : ∀ n, ∃ u x y, IsLevelDatum C z n u x y ∧ ‖LaurentLogarithmicDerivative C x - a‖ ≤ ((l : ℝ) ^ n)⁻¹) : IsLogDerivLimit₂ C z a := by
  have := C.um.1
  intro n u x y hd
  obtain ⟨u', x', y', hd', hb⟩ := h n
  have e : LaurentLogarithmicDerivative C x - a = (LaurentLogarithmicDerivative C x - LaurentLogarithmicDerivative C x') + (LaurentLogarithmicDerivative C x' - a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_logDeriv_sub_le_of_levelDatum C hN1 hL1 hL3 z n u x y u' x' y' hd hd') hb)

theorem isLogDerivLimit_unique (hN1 : N1) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) (a b : K)
    (ha : IsLogDerivLimit₂ C z a) (hb : IsLogDerivLimit₂ C z b) : a = b := by
  have := C.um.1
  refine sub_eq_zero.mp (eq_zero_of_norm_le_mul_inv_prime_pow (l := l) _ 1 fun n => ?_)
  obtain ⟨u, x, y, hd⟩ := exists_levelDatum C hN1 z hz n
  have e : a - b = -(LaurentLogarithmicDerivative C x - a) + (LaurentLogarithmicDerivative C x - b) := by ring
  rw [e, one_mul]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hb n u x y hd))
  rw [norm_neg]; exact ha n u x y hd

theorem exists_isLogDerivLimit (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) :
    ∃ a, IsLogDerivLimit₂ C z a := by
  have := C.um.2.1
  choose u x y hd using exists_levelDatum C hN1 z hz
  set w : ℕ → K := fun n => LaurentLogarithmicDerivative C (x n)
  have hw : ∀ n m, n ≤ m → ‖w m - w n‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact norm_logDeriv_sub_le_of_levelDatum C hN1 hL1 hL3 z n _ _ _ _ _ _ (levelDatum_pow_of_add C hN1 z n k _ _ _ (hd (n + k))) (hd n)
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ht : Tendsto (fun n : ℕ => 2 * ((l : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hl))
    simpa using this.const_mul 2
  have hc : CauchySeq w := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) ht
    rw [dist_eq_norm]
    have e : w n - w m = (w n - w N) - (w m - w N) := by ring
    rw [e, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw N n hn) (hw N m hm))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, isLogDerivLimit_of_exists_levelDatum C hN1 hL1 hL3 z a fun n => ⟨u n, x n, y n, hd n, ?_⟩⟩
  have h2 : Tendsto (fun m => ‖w m - w n‖) atTop (𝓝 ‖a - w n‖) := (ha.sub_const _).norm
  rw [norm_sub_rev]
  exact le_of_tendsto h2 (eventually_atTop.mpr ⟨n, fun m hm => hw n m hm⟩)

end D
end PadicSections.G.LocalCurveModels
