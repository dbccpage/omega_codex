import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.PullbackOnTorsion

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
  (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0) (l : ℕ) (hl : 2 ≤ l)
  (hdiv : ∀ m : ℕ, ∀ x : PicardZero K F', ∃ y : PicardZero K F', (l ^ m) • y = x)
  (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)
  (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
  (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f)
  (hD1 : ∀ V : HPlace K FY, V.deg = 1) (hD1' : ∀ P : HPlace K F', P.deg = 1)

include hU hD' hσh hfix hD1 hD1' in
theorem exists_pullbackPicZeroTorsion_eq_smul (N : ℕ)
    (htriv : ∀ E ∈ DegreeZeroDivisors K FY, N • E ∈ Prin K FY → HDiv.push σ E - E ∈ Prin K FY)
    (x : Pic0Tors K FY N) :
    ∃ y : Pic0Tors K F' N, PullbackPicZeroTorsion hint hU' hD hDP l hl hdiv N y = h • x := by
  obtain ⟨⟨D, hD0⟩, hDx⟩ := QuotientAddGroup.mk_surjective (x : PicardZero K FY)
  have hx0 : N • (x : PicardZero K FY) = 0 := x.2
  have hN : N • D ∈ Prin K FY := by
    rw [← hDx, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hx0
    exact hx0
  have hE0 := pushforward_mem_div0 hint hU' hD hU hD' σ h hσh hfix hDP l hl hdiv hD1 hD1' D hD0
  set E := pf hint hU' hD hU hD' σ h hσh hfix D with hEdef
  have hyT : (QuotientAddGroup.mk (⟨E, hE0⟩ : DegreeZeroDivisors K F') : PicardZero K F') ∈ Pic0Tors K F' N := by
    change N • (QuotientAddGroup.mk (⟨E, hE0⟩ : DegreeZeroDivisors K F') : PicardZero K F') = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change N • E ∈ Prin K F'
    obtain ⟨f, hf, hfD⟩ := hN
    obtain ⟨c, hc, hcD⟩ := exists_isDivOf_divisorPushforward hint hU' hD hU hD' σ h hσh hfix hf hfD
    rw [hEdef, ← map_nsmul]
    exact ⟨c, hc, hcD⟩
  refine ⟨⟨_, hyT⟩, ?_⟩
  apply Subtype.ext
  rw [pullbackPicZeroTorsion_mk]
  change _ = h • (x : PicardZero K FY)
  rw [← hDx, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-(PullbackDivZero hint hU' hD hDP l hl hdiv ⟨E, hE0⟩) +
      h • (⟨D, hD0⟩ : DegreeZeroDivisors K FY) : DegreeZeroDivisors K FY) : HDiv K FY) =
      -(DivisorNorm₂ σ h D - h • D) := by
    change -(pb hint hU' hD E) + h • D = _
    rw [hEdef, divisorPullback_pushforward]
    abel
  rw [e]
  exact (Prin K FY).neg_mem (Nd_sub_nsmul_mem_prin σ h hD1 N htriv D hD0 hN)

end G
end PadicSections

end
