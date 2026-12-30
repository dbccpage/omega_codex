import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace PlacesAlgebraicExtension

open B

variable {K L N : Type} [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N] [Algebra L N]
  [IsScalarTower K L N]

theorem lt_one_iff {V : ValuationSubring N} {y : N} (hy : y ≠ 0) : V.valuation y < 1 ↔ y⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le]
  have hp : 0 < V.valuation y := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
  rw [one_lt_inv₀ hp]

omit [Algebra K L] [Algebra K N] [IsScalarTower K L N] in
theorem comap_ne_top (hal : Algebra.IsAlgebraic L N) (V : ValuationSubring N) (hV : V ≠ ⊤) :
    V.comap (algebraMap L N) ≠ ⊤ := by
  intro h
  apply hV
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, hp0, hpx⟩ := hal.isAlgebraic x
  let q : Polynomial L := p * Polynomial.C (p.leadingCoeff)⁻¹
  have hq : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  refine FiniteZerosPoles.mem_of_root V (q.map (algebraMap L N)) (hq.map _) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    have : q.coeff n ∈ V.comap (algebraMap L N) := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, hpx, zero_mul]

def rest (hal : Algebra.IsAlgebraic L N) (P : HPlace K N) : HPlace K L :=
  ⟨P.1.comap (algebraMap L N), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact P.2.1 c,
    comap_ne_top hal P.1 P.2.2⟩

theorem rest_val (hal : Algebra.IsAlgebraic L N) (P : HPlace K N) :
    (rest hal P).1 = P.1.comap (algebraMap L N) := rfl

omit [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N] in
theorem exists_zero (W : HPlace K L) : ∃ t : L, t ≠ 0 ∧ W.1.valuation t < 1 := by
  have : ∃ y : L, y ∉ W.1 := by
    by_contra h
    push Not at h
    exact W.2.2 (eq_top_iff.2 fun y _ => h y)
  obtain ⟨y, hy⟩ := this
  have hy0 : y ≠ 0 := fun h => hy (h ▸ W.1.zero_mem)
  refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
  rw [lt_one_iff (inv_ne_zero hy0), inv_inv]
  exact hy

omit [Algebra K L] [Algebra K N] [IsScalarTower K L N] in
theorem over_zero (W : ValuationSubring L) (t : L) (ht : t ≠ 0) (htW : W.valuation t < 1)
    (V : ValuationSubring N) (hV : V.comap (algebraMap L N) = W) : V.valuation (algebraMap L N t) < 1 := by
  have ht' : algebraMap L N t ≠ 0 := (map_ne_zero _).2 ht
  rw [lt_one_iff ht', ← map_inv₀]
  rw [lt_one_iff ht] at htW
  intro h
  apply htW
  rw [← hV]
  exact h

end PlacesAlgebraicExtension
end MarkedCurveModel
end G
end PadicSections
