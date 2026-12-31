import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.LinearFactors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussNormIndependence
open GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem v1_const {V : ValuationSubring F} (h1 : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) {ε : Ω}
    (hε : V.valuation (algebraMap Ω F ε) = 1) : ε ∈ b.O ∧ ε⁻¹ ∈ b.O ∧ ε ≠ 0 := by
  have hε0 : ε ≠ 0 := by rintro rfl; rw [map_zero, map_zero] at hε; exact zero_ne_one hε
  refine ⟨(h1 ε).1 ((V.valuation_le_one_iff _).1 hε.le), (h1 _).1 ((V.valuation_le_one_iff _).1 ?_), hε0⟩
  rw [map_inv₀, map_inv₀, hε, inv_one]

theorem gnorm {u : F} {V : ValuationSubring F} (hu : LiesOverGaussPoint₂ b u V) (T : Finset ℕ) (hT : T.Nonempty) (ε : ℕ → Ω)
    (h1 : ∀ k ∈ T, ε k ∈ b.O) (h2 : ∀ k ∈ T, (ε k)⁻¹ ∈ b.O) (h0 : ∀ k ∈ T, ε k ≠ 0) :
    V.valuation (∑ k ∈ T, algebraMap Ω F (ε k) * u ^ k) = 1 := by
  set K := T.max' hT with hKdef
  have hK : K ∈ T := T.max'_mem hT
  have hq : ∀ k ∈ T, ε k / ε K ∈ b.O := fun k hk => by
    rw [div_eq_mul_inv]; exact mul_mem (h1 k hk) (h2 K hK)
  let a : ℕ → b.O := fun k => if h : k ∈ T then ⟨ε k / ε K, hq k h⟩ else 0
  let q : Polynomial b.O := ∑ k ∈ T, C (a k) * X ^ k
  have hcoef : ∀ n, q.coeff n = if n ∈ T then a n else 0 := by
    intro n
    simp only [q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hqK : q.coeff K = 1 := by
    rw [hcoef, if_pos hK]
    simp only [a, dif_pos hK]
    exact Subtype.ext (div_self (h0 K hK))
  have hle : q.natDegree ≤ K := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (T.le_max' k hk)
  have hqm : q.Monic := monic_of_natDegree_le_of_coeff_eq_one K hle hqK
  have hv := gaussValuation_monic_eq_one hu _ q hqm rfl
  have hev : q.eval₂ (ArtinSchreierPicard.up b.O) u = (algebraMap Ω F (ε K))⁻¹ * ∑ k ∈ T, algebraMap Ω F (ε k) * u ^ k := by
    simp only [q, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [a, dif_pos hk]
    show algebraMap Ω F (ε k / ε K) * u ^ k = _
    rw [map_div₀]; ring
  have hKv : V.valuation (algebraMap Ω F (ε K)) = 1 := vunit hu.1 (h0 K hK) (h1 K hK) (h2 K hK)
  have hA : algebraMap Ω F (ε K) ≠ 0 := (_root_.map_ne_zero _).2 (h0 K hK)
  have e : ∑ k ∈ T, algebraMap Ω F (ε k) * u ^ k = algebraMap Ω F (ε K) * q.eval₂ (ArtinSchreierPicard.up b.O) u := by
    rw [hev, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  rw [e, map_mul, hKv, hv, one_mul]

end GaussNormIndependence
end PadicSections.G.LocalCurveModels
