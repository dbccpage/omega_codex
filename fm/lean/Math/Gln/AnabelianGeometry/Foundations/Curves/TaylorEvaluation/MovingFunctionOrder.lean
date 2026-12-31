import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.JetVanishing

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

open scoped Classical

theorem valuation_moving_function_eq_zpow {N m : ℕ} (n : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁)
    (W₁ : HDiv k F) (ph : Fin m → F) (P : HPlace k K₁) (h : ∀ j, VBs (z j) P ≠ ⊤)
    (hy : VBs y P ≠ ⊤) (hd : ∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P) (a : Fin m → k)
    (hdf : IsDivOf k F (∑ r, a r • ph r)
      ((n : ℤ) • ∑ j, VPt (z j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1))
    (V : HPlace k F) (hW : W₁ V = 0) (hy0 : V ≠ y₀) (t : F) (ht : IsUnif V t) :
    V.1.valuation (∑ r, algebraMap k F (a r) * ph r) = V.1.valuation t ^
      ((n : ℤ) * (if ∃ j, VBs (z j) P = V.1 then 1 else 0) + (if VBs y P = V.1 then 1 else 0)) := by
  have := hdf V t ht
  rw [moving_divisor_apply n y₀ y z W₁ P h hy hd V hW hy0] at this
  simp only [Algebra.smul_def] at this
  convert this using 2

theorem valuation_sum_mul_value_eq_one {m : ℕ} (P : HPlace k K₁) (w : HPlace k F) (hresw : VEvValEx w)
    (hresP : VEvValEx P) (ph : Fin m → F) (hph : ∀ r, ph r ∈ w.1) (c : Fin m → K₁) (a : Fin m → k)
    (ha : ∀ r, VValAt P (c r) (a r))
    (hf1 : w.1.valuation (∑ r, algebraMap k F (a r) * ph r) = 1) :
    P.1.valuation (∑ r, c r * algebraMap k K₁ (vEvVal w hresw ⟨ph r, hph r⟩)) = 1 := by
  set b : Fin m → k := fun r => vEvVal w hresw ⟨ph r, hph r⟩ with hb
  have hfm : ∑ r, algebraMap k F (a r) * ph r ∈ w.1 :=
    sum_mem fun r _ => w.1.mul_mem _ _ (w.2.1 _) (hph r)
  have hfv : vEvVal w hresw ⟨_, hfm⟩ = ∑ r, a r * b r := by
    have he : (⟨_, hfm⟩ : w.1) = ∑ r, constantsToValuationRing₃ (K₁ := F) w (a r) * ⟨ph r, hph r⟩ := by
      apply Subtype.val_injective
      show _ = w.1.subtype _
      rw [map_sum]; rfl
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, val_iota]
  have hne : ∑ r, a r * b r ≠ 0 := by
    intro h0
    have := valuation_lt_one_of_value_eq_zero (K₁ := F) w hresw _ hfm (by rw [hfv, h0])
    rw [hf1] at this; exact lt_irrefl _ this
  have hcm : ∀ r, c r ∈ P.1 := fun r => mem_place_of_hasValueAt P (ha r)
  have hgm : ∑ r, c r * algebraMap k K₁ (b r) ∈ P.1 :=
    sum_mem fun r _ => P.1.mul_mem _ _ (hcm r) (P.2.1 _)
  refine valuation_eq_one_of_value_ne_zero₄ P hresP _ hgm ?_
  have he : (⟨_, hgm⟩ : P.1) = ∑ r, (⟨c r, hcm r⟩ : P.1) * constantsToValuationRing₃ P (b r) := by
    apply Subtype.val_injective
    show _ = P.1.subtype _
    rw [map_sum]; rfl
  rw [he, map_sum]
  convert hne using 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, val_iota, vEvVal_eq P hresP ⟨c r, hcm r⟩ (ha r)]

end G
end PadicSections

end
