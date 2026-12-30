import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.EntryCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace TwistMatrixEntry
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift PadicSections.G.TwistValuationPowers PadicSections.G.TwistCoefficients PadicSections.G.TwistSeriesIdentity PadicSections.G.TwistMatrixCoefficients

variable {k : Type} [Field k]

theorem entry (p g : ℕ) [hp : Fact p.Prime] [CharP k p] (d : Fin g → k)
    (a : Fin g × Fin (p - 1) → Fin g → ℕ → k)
    (ah : Fin g × Fin (p - 1) → Fin g → Fin (p - 1) → ℕ → k)
    (hK : ∀ r j (s : Fin (p - 1)) M0, a r j (p * M0 + ((s : ℕ) + 1)) =
      (∑ s' : Fin (p - 1), gam (d j) ((s' : ℕ) + 1) ((s : ℕ) + 1) * ah r j s' M0) ^ p) :
    (Matrix.of fun (r js : Fin g × Fin (p - 1)) => HPsEnt p js.1 ((js.2 : ℕ) + 1) (a r js.1)) =
      (MvPowerSeries.map (σ := Fin g) (frobenius k p)).mapMatrix
        ((Matrix.of fun (r js : Fin g × Fin (p - 1)) => HPsEnt 1 js.1 0 (ah r js.1 js.2)) *
          Matrix.of fun (js' js : Fin g × Fin (p - 1)) =>
            MvPowerSeries.C (σ := Fin g) (if js'.1 = js.1 then
              gam (d js.1) ((js'.2 : ℕ) + 1) ((js.2 : ℕ) + 1) else 0)) := by
  ext r ⟨j, s⟩ mon
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    MvPowerSeries.coeff_map, map_sum, MvPowerSeries.coeff_mul_C, mul_ite, mul_zero,
    Fintype.sum_prod_type_right, hc]
  split_ifs with h
  · rw [hK, ← frobenius_def, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single j (fun x1 _ hne => by rw [if_neg hne, map_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl, if_pos h, one_mul, add_zero, mul_comm]
  · refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x1 _ => ?_).symm
    split_ifs with h1 h2
    · rw [h1] at h2; exact absurd h2 h
    · simp
    · simp

end TwistMatrixEntry
end G
end PadicSections
