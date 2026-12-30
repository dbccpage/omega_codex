import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.NormDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB3
  PadicSections.H.YFixQuotB4

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)

theorem deg_pullback_eq_zero (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0) (l : ℕ) (hl : 2 ≤ l)
    (hdiv : ∀ m : ℕ, ∀ x : PicardZero K F', ∃ y : PicardZero K F', (l ^ m) • y = x)
    (D' : HDiv K F') (hD0 : D' ∈ DegreeZeroDivisors K F') : HDiv.deg (pb hint hU' hD D') = 0 := by
  have hφ : (Prin K F').addSubgroupOf (DegreeZeroDivisors K F') ≤ (degPullbackDivZero hint hU' hD).ker := by
    intro E hE
    rw [AddSubgroup.mem_addSubgroupOf] at hE
    rw [AddMonoidHom.mem_ker]
    exact hDP _ (divisorPullback_mem_principal hint hU' hD hE)
  have hx : ∀ x : PicardZero K F', QuotientAddGroup.lift _ (degPullbackDivZero hint hU' hD) hφ x = 0 := by
    intro x
    set ψ := QuotientAddGroup.lift _ (degPullbackDivZero hint hU' hD) hφ
    obtain ⟨y, hy⟩ := hdiv (ψ x).natAbs x
    have h1 : ψ x = ((l ^ (ψ x).natAbs : ℕ) : ℤ) * ψ y := by
      conv_lhs => rw [← hy]
      rw [map_nsmul, nsmul_eq_mul]
    have hlt : (ψ x).natAbs < l ^ (ψ x).natAbs := Nat.lt_pow_self (by omega)
    apply Int.eq_zero_of_abs_lt_dvd ⟨_, h1⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hlt
  exact hx (QuotientAddGroup.mk ⟨D', hD0⟩)

theorem deg_pullback_eq_deg_mul (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0) (l : ℕ) (hl : 2 ≤ l)
    (hdiv : ∀ m : ℕ, ∀ x : PicardZero K F', ∃ y : PicardZero K F', (l ^ m) • y = x)
    (hD1' : ∀ P : HPlace K F', P.deg = 1) (D' : HDiv K F') (P0 : HPlace K F') :
    HDiv.deg (pb hint hU' hD D') =
      HDiv.deg D' * HDiv.deg (pb hint hU' hD (Finsupp.single P0 1)) := by
  have h := deg_pullback_eq_zero hint hU' hD hDP l hl hdiv _ (deg_sub_smul hD1' D' P0)
  change degHom K FY (pb hint hU' hD (D' - HDiv.deg D' • Finsupp.single P0 1)) = 0 at h
  rw [map_sub, map_zsmul, map_sub, map_zsmul, smul_eq_mul] at h
  change HDiv.deg _ - HDiv.deg D' * HDiv.deg _ = 0 at h
  linarith

variable (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)
  (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
  (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f)

theorem pushforward_mem_div0 (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0) (l : ℕ) (hl : 2 ≤ l)
    (hdiv : ∀ m : ℕ, ∀ x : PicardZero K F', ∃ y : PicardZero K F', (l ^ m) • y = x)
    (hD1 : ∀ V : HPlace K FY, V.deg = 1) (hD1' : ∀ P : HPlace K F', P.deg = 1)
    (D : HDiv K FY) (hD0 : D ∈ DegreeZeroDivisors K FY) : pf hint hU' hD hU hD' σ h hσh hfix D ∈ DegreeZeroDivisors K F' := by
  rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
  change HDiv.deg (pf hint hU' hD hU hD' σ h hσh hfix D) = 0
  by_cases h0 : pf hint hU' hD hU hD' σ h hσh hfix D = 0
  · rw [h0]; rfl
  obtain ⟨P0, -⟩ := Finsupp.support_nonempty_iff.2 h0
  have e1 := deg_pullback_eq_deg_mul hint hU' hD hDP l hl hdiv hD1' (pf hint hU' hD hU hD' σ h hσh hfix D) P0
  rw [divisorPullback_pushforward, PadicSections.H.YFixQuotB5.deg_divisorNorm hD1] at e1
  have hD0' : HDiv.deg D = 0 := hD0
  rw [hD0', mul_zero] at e1
  have hc := deg_pullback_single_pos hint hU' hD hU hD1 P0
  rcases mul_eq_zero.1 e1.symm with e | e
  · exact e
  · exact absurd e hc.ne'

end G
end PadicSections

end
