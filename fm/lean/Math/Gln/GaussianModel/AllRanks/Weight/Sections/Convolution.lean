import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section

namespace Grand.Sections

open Maass MeasureTheory Filter Topology Pointwise

variable {G : HaarGroup} (ψ β : Profile G) {δ : ℝ}

theorem mem_of_cross {u g : G} (h : ψ (u * g) * β u ≠ 0) : g ∈ (tsupport β)⁻¹ * tsupport ψ :=
  ⟨u⁻¹, by simpa using subset_tsupport _ (right_ne_zero_of_mul h), u * g, subset_tsupport _ (left_ne_zero_of_mul h), by simp⟩

def cross : Profile G := .ofFun (fun g => ∫ u, ψ (u * g) * β u) (fun _ => integral_nonneg fun _ => mul_nonneg (ψ.nonneg _) (β.nonneg _))
  (continuousOn_univ.1 <| continuousOn_integral_of_compact_support β.hasCompactSupport (Continuous.continuousOn (by fun_prop))
    fun _ _ _ n => by simp [image_eq_zero_of_notMem_tsupport n])
  (.intro (IsCompact.mul (IsCompact.inv β.hasCompactSupport) ψ.hasCompactSupport) fun _ n =>
    integral_eq_zero_of_ae (.of_forall fun _ => by_contra fun h => n (mem_of_cross ψ β h)))

theorem integrable_cross (g : G) : Integrable fun u => ψ (u * g) * β u :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) β.hasCompactSupport.mul_left

theorem cross_apply (g) : cross ψ β g = ∫ u, ψ (u * g) * β u := rfl

@[simp] theorem mass_cross : (cross ψ β).mass = ψ.mass * β.mass := by
  simp only [Divisor.mass_eq_integral, cross_apply]
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)]
  · simp [integral_mul_const, integral_mul_left_eq_self, integral_const_mul]
  exact .intro ((IsCompact.mul (IsCompact.inv β.hasCompactSupport) ψ.hasCompactSupport).prod β.hasCompactSupport) fun _ n =>
    by_contra fun h => n ⟨mem_of_cross ψ β h, subset_tsupport _ (right_ne_zero_of_mul h)⟩

theorem exists_cross_le {s : Set (Profile G)} (h : s ∈ thin G) (p : 0 < δ) : ∃ (n : ℕ) (α : Fin n → Profile G) (x : Fin n → G), (∀ i, α i ∈ s) ∧
    ∑ i, (α i).about (x i) = ψ ∧ (cross ψ β).lower (2 * δ * ψ.mass) ≤ ∑ i, (α i).mass • (β.star.lower δ).about (x i) := by
  have near : ∀ᶠ u : G in 𝓝 1, ∀ y, β (u * y) ≤ β y + δ :=
    ((continuous_inv.tendsto' 1 1 inv_one).eventually (β.eventually_le_add p)).mono fun u h y => by simpa using h (u * y)
  obtain ⟨n, α, x, m, e⟩ := ψ.exists_cells (inter_mem h (thin_support near))
  refine ⟨n, α, x, fun i => (m i).1.1, e, Divisor.le_def.2 fun g => ?_⟩
  have z := ψ.mass_nonneg
  rw [Divisor.lower_apply, max_eq_left (a := 2 * δ * _) (by positivity)]
  refine max_le (sub_le_iff_le_add.2 ?_) (Divisor.nonneg ..)
  subst e
  simp only [cross_apply, Divisor.sum_apply, Divisor.mass_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_cross _ β g]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_mul_right_eq_self _ (x i * g⁻¹)]
  calc _ ≤ ∫ u, α i u * (β (x i * g⁻¹) + δ) :=
        integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (Divisor.nonneg ..) (Divisor.nonneg ..)) ((α i).integrable.mul_const _) <| .of_forall fun u => by
          by_cases o : α i u = 0
          · simp [mul_assoc, o]
          · simpa [mul_assoc] using mul_le_mul_of_nonneg_left ((m i).1.2 (subset_tsupport _ o) (x i * g⁻¹)) ((α i).nonneg u)
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left (le_max_left (β (x i * g⁻¹) - δ) 0) (α i).mass_nonneg
      simp [integral_mul_const, ← Divisor.mass_eq_integral, p.le]; linarith

end Grand.Sections
