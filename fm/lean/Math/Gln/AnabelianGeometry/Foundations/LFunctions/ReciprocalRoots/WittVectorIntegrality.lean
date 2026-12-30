import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Statement

noncomputable section

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData HE

private theorem norm_le_one_of_mem_padicInt_union_teichmuller {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (Q : ℕ)
    (x : PadicAlgCl p)
    (hx : x ∈ (fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ om.om '' {x | x ^ Q = x}) :
    ‖x‖ ≤ 1 := by
  rcases hx with ⟨z, -, rfl⟩ | ⟨y, -, rfl⟩
  · rw [PadicAlgCl.norm_extends]
    exact z.2
  · by_cases hy : y = 0
    · rw [hy, om.zero, norm_zero]; exact zero_le_one
    · obtain ⟨n, hn, h⟩ := om.root y hy
      have hN : p ^ n - 1 ≠ 0 := by
        have h2 : 2 ≤ p ^ n := by
          calc 2 ≤ p := (Fact.out : p.Prime).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
        omega
      have h1 : ‖om.om y‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, h, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp h1).le

theorem wittVectorsIntegral_holds : WittVectorsIntegral := by
  intro p _ k _ om Q x hx
  induction hx using Subring.closure_induction with
  | mem y hy => exact norm_le_one_of_mem_padicInt_union_teichmuller om Q y hy
  | zero => simp
  | one => simp
  | add a b _ _ ha hb => exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  | neg a _ ha => rwa [norm_neg]
  | mul a b _ _ ha hb =>
      rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

end WittIntegralReciprocalRoots
end G
end PadicSections
