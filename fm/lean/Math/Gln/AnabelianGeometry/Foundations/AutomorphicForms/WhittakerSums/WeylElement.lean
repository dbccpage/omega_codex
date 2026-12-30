import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem rel_swap_idele_inv (d : AD l ka K) (hpi : ∀ V, B.IsUnif V (d.pi V : K)) (D Dx : B.HDiv ka K)
    (x : Ide ka K) (hx : IsIdDiv x Dx) (hM : 0 ≤ -Dx - D) :
    Rel d swapMatrix₅ D (ideleComponentFamily x) (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹) := by
  intro V
  set π : K := (d.pi V : K) with hπ
  set xv : K := ideleComponentFamily x V with hxv
  set e : ℤ := Dx V with he
  set m : ℤ := D V with hm
  have h : π ≠ 0 := Units.ne_zero _
  have hx0 : xv ≠ 0 := Units.ne_zero _
  have hxinv : ideleComponentFamily x⁻¹ V = xv⁻¹ := by
    simp [ideleComponentFamily, hxv]
  have hD' : (Dx - (-Dx - D)) V = e + e + m := by simp [he, hm]; ring
  refine ⟨(d.pi V) ^ (-e), ?_⟩
  have key : (((d.pi V) ^ (-e) : Kˣ) : K) •
      (ballTriangularMatrixInv d (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹) V * swapMatrix₅ * ballTriangularMatrix d D (ideleComponentFamily x) V) =
        !![-(π ^ e / xv), 0; π ^ (-e - m), π ^ (-e) * xv] := by
    rw [Units.val_zpow_eq_zpow_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ballTriangularMatrix, ballTriangularMatrixInv, swapMatrix₅, Matrix.mul_apply, Fin.sum_univ_two, hD', hxinv, ← hπ, ← hxv, ← hm,
        zpow_add₀ h, zpow_neg, zpow_sub₀ h] <;>
      (try field_simp) <;> (try ring_nf) <;> (try simp)
  rw [key]
  have hv : V.1.valuation π ≠ 0 := by simp [h]
  have hvx : V.1.valuation xv = V.1.valuation π ^ e := hx V π (hpi V)
  have hvx0 : V.1.valuation xv ≠ 0 := by simp [hx0]
  have hMV : 0 ≤ -e - m := by
    have := hM V
    simpa [he, hm] using this
  have h00 : V.1.valuation (-(π ^ e / xv)) = 1 := by
    rw [Valuation.map_neg, map_div₀, map_zpow₀, hvx, div_self (zpow_ne_zero _ hv)]
  have h11 : V.1.valuation (π ^ (-e) * xv) = 1 := by
    rw [map_mul, map_zpow₀, hvx, ← zpow_add₀ hv, neg_add_cancel, zpow_zero]
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · show -(π ^ e / xv) ∈ V.1
      rw [← V.1.valuation_le_one_iff, h00]
    · exact V.1.zero_mem
    · show π ^ (-e - m) ∈ V.1
      rw [← V.1.valuation_le_one_iff, map_zpow₀]
      exact zpow_le_one₀ (zero_lt_iff.2 hv) (hpi V).1.le hMV
    · show π ^ (-e) * xv ∈ V.1
      rw [← V.1.valuation_le_one_iff, h11]
  · rw [Matrix.det_fin_two_of, zero_mul, sub_zero, map_mul, h00, h11, mul_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
