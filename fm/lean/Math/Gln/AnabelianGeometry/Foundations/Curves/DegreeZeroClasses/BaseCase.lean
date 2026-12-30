import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.ReducedDivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.RemovingReducedPart
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PowerMultiplication
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.OrderGap
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem goodDivisorSetsNonempty_of (hBase : FunctionFieldBaseFacts) (hW : GeneralReducedMembersAllChar) : GoodDivisorSetsNonempty := by
  intro hM hH hDv p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF
  have hs : IsOddCharFunctionField p k F := ⟨inferInstance, inferInstance, hp, hp2, hFF⟩
  obtain ⟨⟨g0, hg0⟩, hunif, -, -, hinf, hdeg1, -⟩ := hBase k F hFF
  obtain ⟨B₁, hB₁, hB₁all⟩ := hM p k F hp hp2 hFb hFF
  obtain ⟨B, hB, hle, hBd⟩ := exists_reducedEffectiveDivisor_ge_deg_add_le hinf hdeg1 B₁ hB₁ (2 * g0 + 1 - B₁.deg).toNat
  have hBdeg : 2 * (g0 : ℤ) + 1 ≤ B.deg := by omega
  have hBr : ∀ V, B V = 0 ∨ B V = 1 := by
    intro V; have h0 := hB.1 V; have h1 := hB.2 V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0; omega
  have h6 := exactFormRemoveReducedPart_of_removePoint p (exactFormRemovePoint_of_valuationGap p (exact_form_valuation_gap_holds p)) k F hs
  have h5 := goodPairClassInvariance_of_pthPowerInvariance p l n (exactFormPthPowerInvariance_holds p) k F hs
  refine ⟨B, hB, ⟨g0, hg0, hBdeg⟩, ?_⟩
  intro i hi0 hin hli
  have hn0 : 0 < n := by omega
  have hep : p * i / n < p := by
    rw [Nat.div_lt_iff_lt_mul hn0]; exact Nat.mul_lt_mul_of_pos_left hin hp.pos
  obtain ⟨D₀, hD₀, hTh⟩ := hH p k F hp hp2 hFb hFF
  have hred : ∀ D : HDiv k F, D.deg = 0 →
      ∃ A : HDiv k F, (∀ V, A V = 0 ∨ A V = 1) ∧ A - B + (n : ℤ) • D ∈ Prin k F := by
    intro D hD
    have hG : (B - (n : ℤ) • D).deg = B.deg := by
      rw [divisor_deg_sub₈, divisor_deg_zsmul₅, hD]; ring
    obtain ⟨A, hA, hAp⟩ := exists_reduced_divisor_linearly_equivalent p (hW p) hs g0 hg0 (B - (n : ℤ) • D) (by rw [hG]; exact hBdeg)
      (by rw [hG]; omega)
    exact ⟨A, hA, by convert hAp using 1; abel⟩
  have hnn : ∀ A : HDiv k F, (∀ V, A V = 0 ∨ A V = 1) → 0 ≤ A := by
    intro A hA V; rcases hA V with h | h <;> simp [h]
  rcases Nat.eq_zero_or_pos (p * i / n) with he0 | hepos
  ·
    obtain ⟨D, hD, hDp⟩ := hDv k F hFb hFF i hi0 D₀ hD₀
    obtain ⟨A, hA, hAp⟩ := hred D hD
    refine ⟨D, hD, A, hnn A hA, hAp, ?_⟩
    rw [he0]
    have hx : ((p * i : ℕ) : ℤ) • D + ((0 : ℕ) : ℤ) • A - ((0 + 1 : ℕ) : ℤ) • B =
        (p : ℤ) • ((i : ℤ) • D) - B := by
      rw [smul_smul]; push_cast; simp
    rw [hx, h6 _ B hBr]
    exact fun h => hTh ((h5 A B _ _ hDp).2.1.1 h)
  rcases Nat.lt_or_ge (p * i / n) (p - 1) with hemid | hetop
  ·
    obtain ⟨f, Df, hf, hfL, hfD, hex⟩ :=
      hB₁all B hB hle (p * i / n) hepos (by omega)
    have hA : ∀ V, -B V ≤ Df V := (inL_iff_neg_le_divisor hunif hfD).1 (mem_lSp_iff_inL.1 hfL)
    refine ⟨0, map_zero (degHom k F), Df + B, ?_, ⟨f, hf, by simpa using hfD⟩, ?_⟩
    · intro V; have := hA V; simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add,
        Pi.add_apply]; omega
    · simpa using hex
  ·
    have he : p * i / n = p - 1 := by omega
    have hni : 1 ≤ n - i := by omega
    have hD0' : (-D₀).deg = 0 := by rw [show -D₀ = (-1 : ℤ) • D₀ by simp, divisor_deg_zsmul₅, hD₀]; ring
    obtain ⟨D, hD, hDp⟩ := hDv k F hFb hFF (n - i) hni (-D₀) hD0'
    obtain ⟨A, hA, hAp⟩ := hred D hD
    refine ⟨D, hD, A, hnn A hA, hAp, ?_⟩
    obtain ⟨f, hf, hfD⟩ := hAp
    have hcl : ((i : ℤ) - n) • D - D₀ ∈ Prin k F := by
      have := (Prin k F).neg_mem hDp
      convert this using 1
      rw [Nat.cast_sub (by omega : i ≤ n)]
      rw [sub_smul, sub_smul]; abel
    rw [he]
    have hx : ((p * i : ℕ) : ℤ) • D + ((p - 1 : ℕ) : ℤ) • A - ((p - 1 + 1 : ℕ) : ℤ) • B =
        ((p : ℤ) • (((i : ℤ) - n) • D) - A) + (p : ℤ) • (A - B + (n : ℤ) • D) := by
      rw [Nat.sub_add_cancel hp.one_le, Nat.cast_sub hp.one_le]
      push_cast
      simp only [smul_smul, smul_add, smul_sub, sub_smul]
      abel
    rw [hx, exactFormPthPowerInvariance_holds p k F hs _ _ f hf hfD, h6 _ A hA]
    exact fun h => hTh ((h5 A B _ _ hcl).2.1.1 h)

end G
end PadicSections
