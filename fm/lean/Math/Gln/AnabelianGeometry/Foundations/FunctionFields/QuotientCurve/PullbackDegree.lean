import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.DivisorPushforward

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotB4

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB3

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)
  (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)

theorem divisorPullback_mem_principal {D' : HDiv K F'} (hD' : D' ∈ Prin K F') : pb hint hU' hD D' ∈ Prin K FY := by
  obtain ⟨f, hf, hfD⟩ := hD'
  exact ⟨algebraMap F' FY f, (map_ne_zero _).2 hf, isDivOf_algebraMap_pullback hint hU' hD hf hfD⟩

def degPullbackDivZero : DegreeZeroDivisors K F' →+ ℤ := (degHom K FY).comp ((pb hint hU' hD).comp (DegreeZeroDivisors K F').subtype)

theorem deg_pullback_eq_zero_of_mem_degreeZero (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0)
    (hdiv : ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero K F', ∃ y : PicardZero K F', N • y = x)
    (D' : HDiv K F') (hD0 : D' ∈ DegreeZeroDivisors K F') : HDiv.deg (pb hint hU' hD D') = 0 := by
  have hφ : (Prin K F').addSubgroupOf (DegreeZeroDivisors K F') ≤ (degPullbackDivZero hint hU' hD).ker := by
    intro E hE
    rw [AddSubgroup.mem_addSubgroupOf] at hE
    rw [AddMonoidHom.mem_ker]
    exact hDP _ (divisorPullback_mem_principal hint hU' hD hE)
  have hx : ∀ x : PicardZero K F', QuotientAddGroup.lift _ (degPullbackDivZero hint hU' hD) hφ x = 0 := by
    intro x
    set ψ := QuotientAddGroup.lift _ (degPullbackDivZero hint hU' hD) hφ
    obtain ⟨y, hy⟩ := hdiv ((ψ x).natAbs + 1) (by omega) x
    have h1 : ψ x = (((ψ x).natAbs + 1 : ℕ) : ℤ) * ψ y := by
      conv_lhs => rw [← hy]
      rw [map_nsmul, nsmul_eq_mul]
    apply Int.eq_zero_of_abs_lt_dvd ⟨_, h1⟩
    rw [Int.abs_eq_natAbs]
    omega
  exact hx (QuotientAddGroup.mk ⟨D', hD0⟩)

theorem deg_sub_smul (hD1' : ∀ P : HPlace K F', P.deg = 1) (D' : HDiv K F') (P0 : HPlace K F') :
    D' - HDiv.deg D' • Finsupp.single P0 1 ∈ DegreeZeroDivisors K F' := by
  rw [DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, map_zsmul]
  change HDiv.deg D' - HDiv.deg D' • HDiv.deg (Finsupp.single P0 (1 : ℤ)) = 0
  rw [PadicSections.K.HyperellipticPrincipalDivisors.deg_single hD1', smul_eq_mul, mul_one, sub_self]

theorem deg_divisorPullback (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0)
    (hdiv : ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero K F', ∃ y : PicardZero K F', N • y = x)
    (hD1' : ∀ P : HPlace K F', P.deg = 1) (D' : HDiv K F') (P0 : HPlace K F') :
    HDiv.deg (pb hint hU' hD D') =
      HDiv.deg D' * HDiv.deg (pb hint hU' hD (Finsupp.single P0 1)) := by
  have h := deg_pullback_eq_zero_of_mem_degreeZero hint hU' hD hDP hdiv _ (deg_sub_smul hD1' D' P0)
  change degHom K FY (pb hint hU' hD (D' - HDiv.deg D' • Finsupp.single P0 1)) = 0 at h
  rw [map_sub, map_zsmul, map_sub, map_zsmul, smul_eq_mul] at h
  change HDiv.deg _ - HDiv.deg D' * HDiv.deg _ = 0 at h
  linarith

include hU in
theorem deg_pullback_single_pos (hD1 : ∀ V : HPlace K FY, V.deg = 1) (P0 : HPlace K F') :
    0 < HDiv.deg (pb hint hU' hD (Finsupp.single P0 1)) := by
  classical
  rw [PadicSections.K.HyperellipticPrincipalDivisors.deg_eq_sum hD1]
  obtain ⟨Q0, hQ0⟩ := exists_above (K := K) (FY := FY) P0
  have hres : res hint Q0 = P0 := (res_eq_iff hint Q0 P0).2 hQ0
  have hval : ∀ Q, 0 ≤ pb hint hU' hD (Finsupp.single P0 1) Q := fun Q => by
    rw [divisorPullback_apply₃, Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (ram_pos hint hU' hD hU Q).le zero_le_one
    · rw [mul_zero]
  have hpos : 0 < pb hint hU' hD (Finsupp.single P0 1) Q0 := by
    rw [divisorPullback_apply₃, hres, Finsupp.single_eq_same, mul_one]
    exact ram_pos hint hU' hD hU Q0
  rw [Finsupp.sum]
  exact Finset.sum_pos' (fun Q _ => hval Q) ⟨Q0, Finsupp.mem_support_iff.2 hpos.ne', hpos⟩

end YFixQuotB4
end H
end PadicSections
