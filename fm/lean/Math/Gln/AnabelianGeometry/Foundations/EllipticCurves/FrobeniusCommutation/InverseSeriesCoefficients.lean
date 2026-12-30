import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.FromUnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def InverseSeriesCoeff {S : Type} [CommRing S] (p : ℕ → S) : ℕ → S
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), p (k + 1) * InverseSeriesCoeff p (n - k)
decreasing_by omega

theorem norm_inverseSeriesCoeff_le_one {l : ℕ} [Fact l.Prime] (p : ℕ → ℂ_[l]) (hp : ∀ k, ‖p k‖ ≤ 1) (n : ℕ) : ‖InverseSeriesCoeff p n‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [InverseSeriesCoeff]
    | succ n =>
      rw [InverseSeriesCoeff, norm_neg]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro k _
      rw [norm_mul]
      exact mul_le_one₀ (hp _) (norm_nonneg _) (ih _ (by omega))

theorem sum_mul_inverseSeriesCoeff {S : Type} [CommRing S] (p : ℕ → S) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if k = 0 then 1 else p k) * InverseSeriesCoeff p (n - k) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [InverseSeriesCoeff]
  | succ n =>
    have h1 : ∀ k ∈ Finset.range (n + 1), (if k + 1 = 0 then (1 : S) else p (k + 1)) * InverseSeriesCoeff p (n + 1 - (k + 1)) =
        p (k + 1) * InverseSeriesCoeff p (n - k) := fun k _ => by rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_add_right]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl h1, if_pos rfl, one_mul, Nat.sub_zero, if_neg (Nat.succ_ne_zero n)]
    have h2 : InverseSeriesCoeff p (n + 1) = -∑ k : Fin (n + 1), p (k + 1) * InverseSeriesCoeff p (n - k) := by rw [InverseSeriesCoeff]
    rw [h2, Fin.sum_univ_eq_sum_range (fun k => p (k + 1) * InverseSeriesCoeff p (n - k)) (n + 1)]
    ring

end PadicSections.G.LocalCurveModels
