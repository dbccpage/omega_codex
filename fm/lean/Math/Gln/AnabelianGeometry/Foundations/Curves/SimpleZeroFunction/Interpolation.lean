import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.GaussCoordinate
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.FinitenessAtPlaces
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.LocalRing
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace SimpleZeroInterpolation

theorem deg_sum {K F : Type} [Field K] [Field F] [Algebra K F] (s : Finset (HPlace K F)) (f : HPlace K F → HDiv K F) :
    HDiv.deg (∑ x ∈ s, f x) = ∑ x ∈ s, HDiv.deg (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, divisor_deg_add₄, ih]

theorem lt_of_pos {K F : Type} [Field K] [Field F] [Algebra K F] {V : HPlace K F} {π f : F} (hπ : IsUnif V π)
    {e : ℤ} (he : 0 < e) (hf : V.1.valuation f = V.1.valuation π ^ e) : V.1.valuation f < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = (m : ℤ) + 1 := ⟨e.toNat - 1, by omega⟩
  rw [hf, zpow_add₀ (valuation_ne_zero_of_isUnif₄ hπ), zpow_natCast, zpow_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (le_of_lt hπ.1) _)) hπ.1

theorem sq_y {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsFunField K F)
    (Q : HPlace K F) (Zs : Finset (HPlace K F)) (hQ : Q ∉ Zs) :
    ∃ y : F, Val Q y 1 ∧ ∀ Z ∈ Zs, Val Z y 0 := by
  obtain ⟨-, hu, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset (insert Q Zs)
  have hP0Q : P0 ≠ Q := fun h => hP0 (h ▸ Finset.mem_insert_self _ _)
  have hP0Z : P0 ∉ Zs := fun h => hP0 (Finset.mem_insert_of_mem h)
  set N : ℕ := 2 * g + Zs.card
  set D : HDiv K F := Finsupp.single P0 (N : ℤ) - ∑ Z ∈ Zs, Finsupp.single Z 1 with hD
  have hdeg : 2 * (g : ℤ) ≤ D.deg := by
    rw [hD, divisor_deg_sub₄, deg_sum]
    have h1 : HDiv.deg (Finsupp.single P0 (N : ℤ)) = N := by
      rw [divisor_deg_single₃, hdeg1]; simp
    have h2 : ∀ Z ∈ Zs, HDiv.deg (Finsupp.single Z (1 : ℤ)) = 1 := fun Z _ => by
      rw [divisor_deg_single₃, hdeg1]; simp
    rw [h1, Finset.sum_congr rfl h2]; simp [N]
  obtain ⟨f, E, ⟨hf0, hfE⟩, hpos, hzero⟩ := hsec D hdeg Q
  have hDQ : D Q = 0 := by
    rw [hD, Finsupp.sub_apply, Finsupp.single_apply, if_neg hP0Q, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_zero fun Z hZ => by rw [Finsupp.single_apply, if_neg (fun h : Z = Q => hQ (h ▸ hZ))]]; simp
  have hEQ : E Q = 0 := by
    have := hzero; rw [Finsupp.add_apply, hDQ, add_zero] at this; exact this
  obtain ⟨π, hπ⟩ := hu Q
  have hvf : Q.1.valuation f = 1 := by rw [hfE Q π hπ, hEQ, zpow_zero]
  have hfQ : f ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (le_of_eq hvf)
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF Q hfQ
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 hc; rw [hvf] at this; exact lt_irrefl _ this
  refine ⟨algebraMap K F c⁻¹ * f, ?_, fun Z hZ => ?_⟩
  · have := ZeroSetFiniteness.val_mul (ValuationChartEvaluation.val_alg (W := Q) c⁻¹) hc hfQ
    rwa [inv_mul_cancel₀ hc0] at this
  · have hZP : Z ≠ P0 := fun h => hP0Z (h ▸ hZ)
    have hDZ : D Z = -1 := by
      rw [hD, Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hZP),
        Finsupp.finsetSum_apply, Finset.sum_eq_single Z (fun Z' _ h => by rw [Finsupp.single_apply, if_neg h])
        (fun h => absurd hZ h), Finsupp.single_eq_same]; simp
    have hEZ : 0 < E Z := by
      have := hpos Z; rw [Finsupp.add_apply, hDZ, Finsupp.coe_zero, Pi.zero_apply] at this; omega
    obtain ⟨πZ, hπZ⟩ := hu Z
    have hlt := lt_of_pos hπZ hEZ (hfE Z πZ hπZ)
    rw [mul_comm]
    exact ZeroSetFiniteness.val_mul_zero (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 hlt) (Z.2.1 _)

end SimpleZeroInterpolation
end PadicSections.G.LocalCurveModels
