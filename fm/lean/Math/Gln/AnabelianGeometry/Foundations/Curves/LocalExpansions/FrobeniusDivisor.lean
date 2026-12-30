import Gln.AnabelianGeometry.Foundations.LFunctions.CharacteristicPolynomial.Existence
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace OrderBoundMultiplication

open FunctionFieldLFunctionRoots

theorem orderGe_mul {k L : Type} [Field k] [Field L] [Algebra k L] {x : B.HPlace k L} {a b : L}
    {m n : ℤ} (ha : Og x a m) (hb : Og x b n) : Og x (a * b) (m + n) := by
  intro t ht
  have h0 : x.1.valuation t ≠ 0 := by
    rw [ne_eq, map_eq_zero]; exact uniformizer_ne_zero₅ _ t ht
  rw [map_mul, zpow_add₀ h0]
  exact mul_le_mul' (ha t ht) (hb t ht)

theorem mem_riemannRochSpace_iff_forall_order_ge {k L : Type} [Field k] [Field L] [Algebra k L] (D : B.HDiv k L) (f : L) :
    f ∈ B.LSp D ↔ ∀ x, Og x f (-(D x)) := by
  rw [mem_riemannRochSpace_iff₄]; rfl

theorem keep_gen {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra k L] (c : GeometricCurveData ka K k L) (q : ℕ)
    (hC : ∀ (x : B.HPlace k L) (f : L) (n : ℤ), Og x f (-c.K0 x - q * n) →
      Og (c.fr x) (c.C f) (-c.K0 (c.fr x) - n))
    (hsur : Function.Surjective c.fr) (S : B.HDiv k L) (f : L)
    (hf : ∀ x, Og x f (-c.K0 x - q * (S (c.fr x) - c.K0 (c.fr x)))) : c.C f ∈ B.LSp S := by
  rw [mem_riemannRochSpace_iff_forall_order_ge]
  intro y
  obtain ⟨x, rfl⟩ := hsur y
  have := hC x f _ (hf x)
  convert this using 1; ring

end OrderBoundMultiplication
end FunctionFieldLFunctionRoots₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace OrderBoundMultiplication

open FunctionFieldLFunctionRoots

theorem orderBound_keep {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra k L] (c : GeometricCurveData ka K k L) (q : ℕ)
    (hC : ∀ (x : B.HPlace k L) (f : L) (n : ℤ), Og x f (-c.K0 x - q * n) →
      Og (c.fr x) (c.C f) (-c.K0 (c.fr x) - n))
    (hsur : Function.Surjective c.fr) (hbf : ∀ x, c.bl (c.fr x) = c.bl x)
    (v₀ : B.HPlace ka K) (Z : Finset (B.HPlace ka K)) (hv₀ : v₀ ∉ Z) (a₀ : B.HPlace k L)
    (hbl : c.bl a₀ = v₀) (hU : ∀ x, c.bl x = v₀ → x = a₀)
    (hK0 : ∀ x, c.bl x ∈ insert v₀ Z → c.K0 x = 0)
    (H : L) (d E : B.HDiv k L) (hH : ∀ x, Og x H (d x)) (hEa : E a₀ = 0) (hda : d a₀ = (q : ℤ) - 2)
    (hZ : ∀ x, c.bl x ∈ Z → E x = 0 ∧ 0 ≤ d x)
    (hoff : ∀ x, c.bl x ∉ insert v₀ Z → d x = q * E (c.fr x) - E x)
    (s δ : ℤ) (hs : s = δ * ((q : ℤ) - 1) - 1) :
    ∀ e ∈ B.LSp (Finsupp.single a₀ s : B.HDiv k L),
      ∀ w ∈ B.LSp (c.K0 + (-E + Finsupp.single a₀ (δ - 1))),
        c.C (H * e * w) ∈ B.LSp (c.K0 + (-E + Finsupp.single a₀ (δ - 1))) := by
  intro e he w hw
  rw [mem_riemannRochSpace_iff_forall_order_ge] at he hw
  have hfr0 : c.fr a₀ = a₀ := hU _ (by rw [hbf, hbl])
  apply keep_gen c q hC hsur
  intro x
  have hx := orderGe_mul (orderGe_mul (hH x) (he x)) (hw x)
  refine order_ge_of_order_ge_of_le hx ?_
  simp only [Finsupp.add_apply, Finsupp.neg_apply]
  by_cases h0 : c.bl x = v₀
  · have hxa : x = a₀ := hU x h0
    subst hxa
    have hk' : c.K0 x = 0 := hK0 x (by rw [h0]; exact Finset.mem_insert_self _ _)
    rw [hfr0, hk', hEa, hda, hs]
    simp only [Finsupp.single_eq_same]
    nlinarith
  · have hxa : x ≠ a₀ := fun h => h0 (h ▸ hbl)
    have hfa : c.fr x ≠ a₀ := fun h => h0 (by rw [← hbf, h, hbl])
    have ha1 : ¬ (a₀ = x) := fun h => hxa h.symm
    have ha2 : ¬ (a₀ = c.fr x) := fun h => hfa h.symm
    simp only [Finsupp.single_apply, ha1, ha2, if_false]
    by_cases hz : c.bl x ∈ Z
    · have hk' : c.K0 x = 0 := hK0 x (Finset.mem_insert_of_mem hz)
      have hz' : c.bl (c.fr x) ∈ Z := by rw [hbf]; exact hz
      have hk'' : c.K0 (c.fr x) = 0 := hK0 _ (Finset.mem_insert_of_mem hz')
      obtain ⟨hE1, hd1⟩ := hZ x hz
      have hE2 := (hZ _ hz').1
      rw [hk', hk'', hE1, hE2]
      linarith
    · have hn : c.bl x ∉ insert v₀ Z := by
        simp only [Finset.mem_insert, not_or]; exact ⟨h0, hz⟩
      rw [hoff x hn]
      linarith

end OrderBoundMultiplication
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
