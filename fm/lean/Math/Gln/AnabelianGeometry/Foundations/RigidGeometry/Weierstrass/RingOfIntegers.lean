import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem isClosed_finite_extension_padicComplex (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  have := k.2
  exact (k.1.toSubalgebra.toSubmodule).closed_of_finiteDimensional

theorem padicComplex_summable_of_tendsto_zero {f : ℕ → ℂ_[l]} (hf : Tendsto f atTop (nhds 0)) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])

theorem tsum_mem_finite_extension (k : FinitePadicSubfield l) {f : ℕ → ℂ_[l]} (hf : ∀ n, f n ∈ k.1) : (∑' n, f n) ∈ k.1 := by
  by_cases hs : Summable f
  · exact (isClosed_finite_extension_padicComplex k).mem_of_tendsto hs.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N => sum_mem (fun i _ => hf i))
  · rw [tsum_eq_zero_of_not_summable hs]; exact k.1.zero_mem

theorem padicComplex_norm_tsum_le {f : ℕ → ℂ_[l]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖f n‖ ≤ B) : ‖∑' n, f n‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB h

theorem tendsto_mul_zero_of_norm_le_one {a b : ℕ → ℂ_[l]} (ha : Tendsto a atTop (nhds 0)) (hb : ∀ n, ‖b n‖ ≤ 1) :
    Tendsto (fun n => a n * b n) atTop (nhds 0) :=
  squeeze_zero_norm (fun n => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb n))
    (tendsto_zero_iff_norm_tendsto_zero.1 ha)

theorem summable_mul_of_norm_le_one {a b : ℕ → ℂ_[l]} (ha : Tendsto a atTop (nhds 0)) (hb : ∀ n, ‖b n‖ ≤ 1) :
    Summable fun n => a n * b n := padicComplex_summable_of_tendsto_zero (tendsto_mul_zero_of_norm_le_one ha hb)

def FiniteExtIntegers (k : FinitePadicSubfield l) : Subring ℂ_[l] where
  carrier := {z | z ∈ k.1 ∧ ‖z‖ ≤ 1}
  mul_mem' := fun ha hb => ⟨k.1.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨k.1.one_mem, by rw [norm_one]⟩
  add_mem' := fun ha hb => ⟨k.1.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨k.1.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  neg_mem' := fun ha => ⟨k.1.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem finiteExtIntegers_coeff_map_mem (k : FinitePadicSubfield l) (p : Polynomial (FiniteExtIntegers k)) (m : ℕ) :
    (p.map (FiniteExtIntegers k).subtype).coeff m ∈ k.1 ∧ ‖(p.map (FiniteExtIntegers k).subtype).coeff m‖ ≤ 1 := by
  rw [Polynomial.coeff_map]; exact (p.coeff m).2
end
end PadicSections.G.LocalCurveModels
