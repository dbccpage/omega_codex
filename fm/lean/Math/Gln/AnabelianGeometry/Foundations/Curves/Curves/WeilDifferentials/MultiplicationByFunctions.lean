import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

private theorem valuation_uniformizer_ne_zero₄ {k F : Type u} [Field k] [Field F] [Algebra k F]
    (V : HPlace k F) (t : F) (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ V.1 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact V.2.2 (eq_top_iff.2 fun y _ => hc y)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    exact hx
  have h2 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  rw [h0] at h3
  have h4 : V.1.valuation x⁻¹ = 0 := le_antisymm h3 zero_le
  rw [Valuation.zero_iff, inv_eq_zero] at h4
  exact hx0 h4

private theorem inL_of_mem_riemannRochSpace₄ {k F : Type u} [Field k] [Field F] [Algebra k F]
    {B : HDiv k F} {f : F} (hf : f ∈ LSp B) : InL B f := by
  unfold LSp at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t _; simp
  | add x y _ _ hx hy =>
    intro V t ht
    exact (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul c x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hx V t ht)

theorem weilDifferential_smul_mem : WeilDifferentialSmulMem.{u} := by
  intro k F _ _ _ D B f ω hf hω
  have hfL := inL_of_mem_riemannRochSpace₄ hf
  intro a ha
  rw [repartitionDualSmul_apply]
  apply hω
  rcases ha with ha | ⟨f', hf'⟩
  · left
    intro V t ht
    have e : ((f • a : RepartitionSpace k F) : HPlace k F → F) V = f * (a : HPlace k F → F) V := rfl
    rw [e, map_mul]
    have hne := valuation_uniformizer_ne_zero₄ V t ht
    calc V.1.valuation f * V.1.valuation ((a : HPlace k F → F) V)
        ≤ V.1.valuation t ^ (-(B V)) * V.1.valuation t ^ (-((D - B) V)) :=
          mul_le_mul' (hfL V t ht) (ha V t ht)
      _ = V.1.valuation t ^ (-(D V)) := by
          rw [← zpow_add₀ hne]
          congr 1
          rw [Finsupp.sub_apply]
          ring
  · right
    refine ⟨f * f', ?_⟩
    funext V
    show f * (a : HPlace k F → F) V = f * f'
    rw [hf']
    rfl

end K
end PadicSections
