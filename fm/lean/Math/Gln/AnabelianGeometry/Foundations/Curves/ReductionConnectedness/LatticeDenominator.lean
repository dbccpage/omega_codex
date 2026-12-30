import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Idempotent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

def grdNineCLatT (z : L) : Submodule k₁ L where
  carrier := {x | ∃ u ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ u' ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹, x = u + u'}
  add_mem' := by
    rintro _ _ ⟨u, hu, u', hu', rfl⟩ ⟨w, hw, w', hw', rfl⟩
    exact ⟨u + w, GrdNineCGlue_A_add _ hu hw, u' + w', GrdNineCGlue_A_add _ hu' hw', by ring⟩
  zero_mem' := ⟨0, by simpa using GrdNineCGlue_A_alg (k₁ := k₁) z 0, 0,
    by simpa using GrdNineCGlue_A_alg (k₁ := k₁) z⁻¹ 0, by ring⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, u', hu', rfl⟩
    refine ⟨algebraMap k₁ L c * u, GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ c) hu,
      algebraMap k₁ L c * u', GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ c) hu', ?_⟩
    rw [Algebra.smul_def]; ring

theorem GrdNineCLat_of (hCut : GaussLatticeDecomposition) (hMid : SubspacePivotGenerators)
    (hSc : IntegralElementScaling) : GaussLatticeCommonDenominator := by
  intro k₁ L _ _ _ p O z hS
  obtain ⟨a₀, ha₀, r, v, hv, hcut⟩ := hCut k₁ L p O z hS
  obtain ⟨s, t, htT, hmid⟩ := hMid k₁ L O (grdNineCLatT (k₁ := k₁) z) r v hv
  choose α hα α' hα' hαt using htT
  choose c hc0 hcL using fun i => hSc k₁ L p O z hS z (Or.inl rfl) (α i) (hα i)
  choose c' hc0' hcL' using fun i => hSc k₁ L p O z hS z⁻¹ (Or.inr rfl) (α' i) (hα' i)
  set a₂ : O := ∏ i, (c i * c' i) with ha₂
  have ha₂0 : a₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hc0 i) (hc0' i)
  have hOW : ∀ (e : O) (W : ValuationSubring L), GrdGauss O z W → algebraMap k₁ L (e : k₁) ∈ W := by
    intro e W hW
    have h : (e : k₁) ∈ W.comap (algebraMap k₁ L) := by rw [hW.1]; exact e.2
    exact ValuationSubring.mem_comap.1 h
  have hαB : ∀ i, algebraMap k₁ L (a₂ : k₁) * α i ∈ gaussIntegralClosure O z := by
    intro i
    refine ⟨GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ _) (hα i), fun W hW => ?_⟩
    have e : a₂ = c i * (c' i * ∏ j ∈ Finset.univ.erase i, (c j * c' j)) := by
      rw [ha₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    have e2 : algebraMap k₁ L (a₂ : k₁) * α i = algebraMap k₁ L ((c' i * ∏ j ∈ Finset.univ.erase i, (c j * c' j) : O) : k₁) *
        (algebraMap k₁ L (c i : k₁) * α i) := by
      rw [e]
      rw [show ((c i * (c' i * ∏ j ∈ Finset.univ.erase i, (c j * c' j)) : O) : k₁) =
        (c i : k₁) * ((c' i * ∏ j ∈ Finset.univ.erase i, (c j * c' j) : O) : k₁) from rfl, map_mul]
      ring
    rw [e2]
    exact W.mul_mem _ _ (hOW _ W hW) (hcL i W hW)
  have hαB' : ∀ i, algebraMap k₁ L (a₂ : k₁) * α' i ∈ gaussIntegralClosureInv O z := by
    intro i
    refine ⟨GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ _) (hα' i), fun W hW => ?_⟩
    have e : a₂ = c' i * (c i * ∏ j ∈ Finset.univ.erase i, (c j * c' j)) := by
      rw [ha₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    have e2 : algebraMap k₁ L (a₂ : k₁) * α' i = algebraMap k₁ L ((c i * ∏ j ∈ Finset.univ.erase i, (c j * c' j) : O) : k₁) *
        (algebraMap k₁ L (c' i : k₁) * α' i) := by
      rw [e]
      rw [show ((c' i * (c i * ∏ j ∈ Finset.univ.erase i, (c j * c' j)) : O) : k₁) =
        (c' i : k₁) * ((c i * ∏ j ∈ Finset.univ.erase i, (c j * c' j) : O) : k₁) from rfl, map_mul]
      ring
    rw [e2]
    exact W.mul_mem _ _ (hOW _ W hW) (hcL' i W hW)
  refine ⟨a₂ * a₀, mul_ne_zero ha₂0 ha₀, fun y hy hyT => ?_⟩
  obtain ⟨β, hβ, β', hβ', cc, hy0⟩ := hcut y hy hyT
  have hmT : ∑ l, (cc l : k₁) • v l ∈ grdNineCLatT (k₁ := k₁) z := by
    have e : ∑ l, (cc l : k₁) • v l = algebraMap k₁ L (a₀ : k₁) * y - β - β' := by
      rw [hy0]; simp only [Algebra.smul_def]; ring
    rw [e]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ⟨β, hβ.1, 0, by simpa using GrdNineCGlue_A_alg (k₁ := k₁) z⁻¹ 0, by ring⟩)
      ⟨0, by simpa using GrdNineCGlue_A_alg (k₁ := k₁) z 0, β', hβ'.1, by ring⟩
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hyT
  obtain ⟨d, hd⟩ := hmid cc hmT
  have hOB : ∀ e : O, algebraMap k₁ L (e : k₁) ∈ integralGaussSubring O z z := fun e => GrdNineCIdD_cS O z z e
  have hOB' : ∀ e : O, algebraMap k₁ L (e : k₁) ∈ integralGaussSubring O z z⁻¹ := fun e => GrdNineCIdD_cS O z z⁻¹ e
  refine ⟨algebraMap k₁ L (a₂ : k₁) * β + ∑ i, algebraMap k₁ L (d i : k₁) * (algebraMap k₁ L (a₂ : k₁) * α i), ?_,
    algebraMap k₁ L (a₂ : k₁) * β' + ∑ i, algebraMap k₁ L (d i : k₁) * (algebraMap k₁ L (a₂ : k₁) * α' i), ?_, ?_⟩
  · exact (integralGaussSubring O z z).add_mem ((integralGaussSubring O z z).mul_mem (hOB _) hβ)
      ((integralGaussSubring O z z).sum_mem fun i _ => (integralGaussSubring O z z).mul_mem (hOB _) (hαB i))
  · exact (integralGaussSubring O z z⁻¹).add_mem ((integralGaussSubring O z z⁻¹).mul_mem (hOB' _) hβ')
      ((integralGaussSubring O z z⁻¹).sum_mem fun i _ => (integralGaussSubring O z z⁻¹).mul_mem (hOB' _) (hαB' i))
  · have e1 : ∑ l, algebraMap k₁ L (cc l : k₁) * v l = ∑ i, algebraMap k₁ L (d i : k₁) * (α i + α' i) := by
      have := hd
      simp only [Algebra.smul_def] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hαt i]
    have e2 : ((a₂ * a₀ : O) : k₁) = (a₂ : k₁) * (a₀ : k₁) := rfl
    rw [e2, map_mul, mul_assoc, hy0, e1]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf

end G
end PadicSections
