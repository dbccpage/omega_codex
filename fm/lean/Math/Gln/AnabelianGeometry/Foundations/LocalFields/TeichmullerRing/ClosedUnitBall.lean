import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ClosedUnitBall

open KummerReductionSourceData

private def ball (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha

theorem wittElementsIntegral_holds : PadicSections.G.GeoOfTrS.WittElementsIntegral := by
  intro p _ k _ om Q x hx
  have h : TeichmullerWittSubring k om Q ≤ ball p := by
    unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro y (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩)
    · show ‖((z : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1
      rw [PadicAlgCl.norm_extends]
      exact z.norm_le_one
    · show ‖om.om z‖ ≤ 1
      by_cases hz : z = 0
      · rw [hz, om.zero, norm_zero]
        exact zero_le_one
      · obtain ⟨n, hn, he⟩ := om.root z hz
        have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
        have hpos : p ^ n - 1 ≠ 0 := by omega
        have h2 : ‖om.om z‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, he, norm_one]
        exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos).mp h2)
  exact h hx

end ClosedUnitBall
end G
end PadicSections
