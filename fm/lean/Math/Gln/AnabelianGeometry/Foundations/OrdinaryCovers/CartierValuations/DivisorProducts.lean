import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

private lemma prod_zpow_eq_zpow_sum₁₀ {M : Type*} [CommGroupWithZero M] {x : M} (hx : x ≠ 0)
    {ι : Type*} (s : Finset ι) (m : ι → ℤ) : ∏ i ∈ s, x ^ m i = x ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem divisorOfQthRootUnconditional_holds (q : ℕ) : DivisorOfQthRootUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF u D hu hD V t ht
  have h1 := hD V t ht
  rw [map_pow, Finsupp.smul_apply, nsmul_eq_mul, mul_comm (q : ℤ), zpow_mul, zpow_natCast] at h1
  exact (pow_left_inj₀ zero_le zero_le hq.ne_zero).1 h1

theorem divisorProdZPowUnconditional_holds (q : ℕ) : DivisorProdZPowUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF s f D n hf V t ht
  have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  rw [map_prod]
  have e : ∀ i, V.1.valuation (f i ^ n i) = V.1.valuation t ^ (n i * D i V) := by
    intro i
    rw [map_zpow₀, (hf i).2 V t ht, ← zpow_mul, mul_comm]
  simp_rw [e]
  rw [prod_zpow_eq_zpow_sum₁₀ htne, Finsupp.finsetSum_apply]
  simp [Finsupp.smul_apply]

theorem boundedPoleFormsMulUnconditional_holds (q : ℕ) : BoundedPoleFormsMulUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF f D l e j hf hfD η hη
  unfold BoundedPoleForms at hη ⊢
  have key : ∀ ω, FormIn ((j : ℤ) • D) ω →
      FormIn (((j + e * l : ℕ) : ℤ) • D) ((f ^ e)⁻¹ • ω) := by
    intro ω hω V t ht
    obtain ⟨h, rfl, hh⟩ := hω V t ht
    have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    refine ⟨(f ^ e)⁻¹ * h, by rw [mul_smul], ?_⟩
    rw [map_mul, map_inv₀, map_pow, hfD V t ht]
    rw [Finsupp.smul_apply, smul_eq_mul] at hh
    simp only [Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    have hx : ((V.1.valuation t ^ ((l : ℤ) * D V)) ^ e)⁻¹ =
        V.1.valuation t ^ (-((e : ℤ) * l * D V)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
      congr 1
      ring
    rw [hx]
    calc _ ≤ V.1.valuation t ^ (-((e : ℤ) * l * D V)) * V.1.valuation t ^ (-((j : ℤ) * D V)) :=
          mul_le_mul_right hh _
      _ = _ := by
          rw [← zpow_add₀ htne]
          congr 1
          push_cast
          ring
  induction hη using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (key x hx)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

end Z
end PadicSections
