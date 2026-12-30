import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.FiltrationCount

noncomputable section

namespace PadicSections
namespace G

open B

def DivisorPolePart {k K : Type} [Field k] [Field K] [Algebra k K] (D : HDiv k K) : HDiv k K :=
  Finsupp.mapRange (fun n => max (-n) 0) (by simp) D

theorem divisorPolePart_apply {k K : Type} [Field k] [Field K] [Algebra k K] (D : HDiv k K)
    (V : HPlace k K) : DivisorPolePart D V = max (-(D V)) 0 :=
  Finsupp.mapRange_apply (hf := by simp)

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem coordinate_mem_riemannRoch_bound [FiniteDimensional F E]
    (hdF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (huF : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hdE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (huE : ∀ V : HPlace k E, ∃ t, IsUnif V t)
    {n : ℕ} (bs : Module.Basis (Fin n) F E) (A : Fin n → HDiv k F)
    (hA : ∀ i P z, IsIntegralAtPlace P z → (∀ j, i < j → bs.repr z j = 0) → bs.repr z i ≠ 0 →
        -OrderAtPlace P (bs.repr z i) ≤ A i P)
    {x : F} (hx0 : x ≠ 0) {Dx : HDiv k F} (hDx : IsDivOf k F x Dx) {DxE : HDiv k E}
    (isAddHaarMeasureExtensionField : IsDivOf k E (algebraMap F E x) DxE) (m : ℕ) (i : Fin n) (z : E)
    (hz : InL ((m : ℤ) • DivisorPolePart DxE) z) (htz : ∀ j, i < j → bs.repr z j = 0) :
    InL ((m : ℤ) • DivisorPolePart Dx + A i) (bs.repr z i) := by
  by_cases hc : bs.repr z i = 0
  · rw [hc]; exact inRiemannRoch_zero _
  have hz0 : z ≠ 0 := fun h => hc (by rw [h]; simp)
  have hxE0 : algebraMap F E x ≠ 0 := (map_ne_zero _).2 hx0
  have hzQ : ∀ Q : HPlace k E, -((m : ℤ) * max (-(DxE Q)) 0) ≤ OrderAtPlace Q z := fun Q => by
    have := (inRiemannRoch_iff_le_orderAtPlace hdE huE _ hz0).1 hz Q
    rwa [Finsupp.smul_apply, smul_eq_mul, divisorPolePart_apply] at this
  rw [inRiemannRoch_iff_le_orderAtPlace hdF huF _ hc]
  intro P
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, divisorPolePart_apply]
  by_cases hxP : x ∈ P.1
  · have hox : 0 ≤ Dx P := by
      rw [← orderAtPlace_eq huF hDx]; exact (mem_place_iff_orderAtPlace_nonneg hdF huF hx0 P).1 hxP
    have hint : IsIntegralAtPlace P z := isIntegralAtPlace_of_forall_mem_above hdF huF P z fun Q hQ => by
      have hxQ : algebraMap F E x ∈ Q.1 := (mem_placeUnder_iff Q x).1 (hQ ▸ hxP)
      have hoQ : 0 ≤ DxE Q := by
        rw [← orderAtPlace_eq huE isAddHaarMeasureExtensionField]; exact (mem_place_iff_orderAtPlace_nonneg hdE huE hxE0 Q).1 hxQ
      have h1 := hzQ Q
      rw [max_eq_right (by omega), mul_zero, neg_zero] at h1
      exact (mem_place_iff_orderAtPlace_nonneg hdE huE hz0 Q).2 h1
    have := hA i P z hint htz hc
    rw [max_eq_right (by omega), mul_zero, zero_add]
    omega
  · have hox : Dx P < 0 := by
      rw [← orderAtPlace_eq huF hDx]
      by_contra h; exact hxP ((mem_place_iff_orderAtPlace_nonneg hdF huF hx0 P).2 (by omega))
    set c : F := (x ^ m)⁻¹ with hcdef
    have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hx0)
    have hrepr : ∀ j, bs.repr (c • z) j = c * bs.repr z j := fun j => by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hint : IsIntegralAtPlace P (c • z) := isIntegralAtPlace_of_forall_mem_above hdF huF P _ fun Q hQ => by
      have hxQ : algebraMap F E x ∉ Q.1 := fun h => hxP (hQ ▸ (mem_placeUnder_iff Q x).2 h)
      have hoQ : DxE Q < 0 := by
        rw [← orderAtPlace_eq huE isAddHaarMeasureExtensionField]
        by_contra h; exact hxQ ((mem_place_iff_orderAtPlace_nonneg hdE huE hxE0 Q).2 (by omega))
      have h1 := hzQ Q
      rw [max_eq_left (by omega)] at h1
      have hce : algebraMap F E c = ((algebraMap F E x) ^ m)⁻¹ := by
        rw [hcdef, map_inv₀, map_pow]
      have hcE0 : algebraMap F E c ≠ 0 := (map_ne_zero _).2 hc0
      rw [Algebra.smul_def, mem_place_iff_orderAtPlace_nonneg hdE huE (mul_ne_zero hcE0 hz0),
        orderAtPlace_mul hdE huE hcE0 hz0, hce, orderAtPlace_inv hdE huE (pow_ne_zero _ hxE0),
        orderAtPlace_pow hdE huE hxE0, orderAtPlace_eq huE isAddHaarMeasureExtensionField]
      linarith
    have := hA i P (c • z) hint (fun j hj => by rw [hrepr, htz j hj, mul_zero])
      (by rw [hrepr]; exact mul_ne_zero hc0 hc)
    rw [hrepr, orderAtPlace_mul hdF huF hc0 hc, hcdef, orderAtPlace_inv hdF huF (pow_ne_zero _ hx0),
      orderAtPlace_pow hdF huF hx0, orderAtPlace_eq huF hDx] at this
    rw [max_eq_left (by omega)]
    linarith

end G
end PadicSections
