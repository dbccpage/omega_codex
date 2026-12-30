import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PullbackDegree

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotB5

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB3
  PadicSections.H.YFixQuotB4

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

theorem deg_iter (hD1 : ∀ V : HPlace K FY, V.deg = 1) (σ : ConstantPreservingAut₃ K FY) (D : HDiv K FY) (i : ℕ) :
    HDiv.deg ((⇑(HDiv.push σ))^[i] D) = HDiv.deg D := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', PadicSections.K.HyperellipticPrincipalDivisors.deg_push hD1, ih]

theorem deg_divisorNorm (hD1 : ∀ V : HPlace K FY, V.deg = 1) (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (D : HDiv K FY) :
    HDiv.deg (DivisorNorm₂ σ h D) = h * HDiv.deg D := by
  rw [divisorNorm_eq_sum_iterate_push]
  change degHom K FY _ = _
  rw [map_sum]
  change ∑ i ∈ Finset.range h, HDiv.deg ((⇑(HDiv.push σ))^[i] D) = _
  simp only [deg_iter hD1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)
  (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)
  (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
  (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f)

theorem divisorPushforward_mem_degreeZero (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0)
    (hdiv : ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero K F', ∃ y : PicardZero K F', N • y = x)
    (hD1 : ∀ V : HPlace K FY, V.deg = 1) (hD1' : ∀ P : HPlace K F', P.deg = 1)
    (D : HDiv K FY) (hD0 : D ∈ DegreeZeroDivisors K FY) : pf hint hU' hD hU hD' σ h hσh hfix D ∈ DegreeZeroDivisors K F' := by
  rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
  change HDiv.deg (pf hint hU' hD hU hD' σ h hσh hfix D) = 0
  by_cases h0 : pf hint hU' hD hU hD' σ h hσh hfix D = 0
  · rw [h0]; rfl
  obtain ⟨P0, -⟩ := Finsupp.support_nonempty_iff.2 h0
  have e1 := deg_divisorPullback hint hU' hD hDP hdiv hD1' (pf hint hU' hD hU hD' σ h hσh hfix D) P0
  rw [divisorPullback_pushforward, deg_divisorNorm hD1] at e1
  have hD0' : HDiv.deg D = 0 := hD0
  rw [hD0', mul_zero] at e1
  have hc := deg_pullback_single_pos hint hU' hD hU hD1 P0
  rcases mul_eq_zero.1 e1.symm with e | e
  · exact e
  · exact absurd e hc.ne'

end YFixQuotB5
end H
end PadicSections
