import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.PoleDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem divisor_deg_natCast_smul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : HDiv K F) (m : ℕ) : HDiv.deg ((m : ℤ) • D) = (m : ℤ) * HDiv.deg D := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, zero_mul]
    unfold HDiv.deg; simp
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, CPMove_deg_add, ih]; ring

theorem pole_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : HDiv K F) (V : HPlace K F) : 0 ≤ PoleDivisorPart D V := by
  simp [PoleDivisorPart]

theorem divisor_deg_pos_of_nonneg_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) (N : HDiv K F) (hN : ∀ V, 0 ≤ N V) (h0 : N ≠ 0) :
    0 < HDiv.deg N := by
  classical
  unfold HDiv.deg Finsupp.sum
  have hne : N.support.Nonempty := Finsupp.support_nonempty_iff.2 h0
  apply Finset.sum_pos
  · intro V hV
    show 0 < N V * (V.deg : ℤ)
    rw [hdeg V, Nat.cast_one, mul_one]
    exact lt_of_le_of_ne (hN V) (Ne.symm (Finsupp.mem_support_iff.1 hV))
  · exact hne

theorem poleDivisorDegree_inL_zero {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    {D : HDiv K F} (hD : IsDivOf K F x D) (h0 : PoleDivisorPart D = 0) :
    InL (0 : HDiv K F) x := by
  intro V t ht
  have h0' : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have hV : PoleDivisorPart D V = 0 := by rw [h0]; rfl
  have hDV : 0 ≤ D V := by
    simp only [PoleDivisorPart, Finsupp.mapRange_apply] at hV
    omega
  rw [hD V t ht]
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
  exact (zpow_le_one_iff_right_of_lt_one₀ h0' ht.1).2 hDV

end G
end PadicSections
