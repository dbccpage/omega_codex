import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

open Classical in
def ordAt (h : F) (V : B.HPlace K F) : ℤ :=
  if H : ∃ n : ℤ, ∀ t : F, B.IsUnif V t → V.1.valuation h = V.1.valuation t ^ n then H.choose
  else 0

theorem ordAt_spec {h : F} {V : B.HPlace K F} {t0 : F} (ht0 : B.IsUnif V t0) {n0 : ℤ}
    (hn0 : V.1.valuation h = V.1.valuation t0 ^ n0) :
    ∀ t : F, B.IsUnif V t → V.1.valuation h = V.1.valuation t ^ ordAt h V := by
  have H : ∃ n : ℤ, ∀ t : F, B.IsUnif V t → V.1.valuation h = V.1.valuation t ^ n :=
    ⟨n0, fun t ht => by rw [hn0, unif_val V ht0 ht]⟩
  unfold ordAt
  rw [dif_pos H]
  exact H.choose_spec

theorem div_of_local {h : F}
    (hex : ∀ V : B.HPlace K F, ∃ t : F, B.IsUnif V t ∧
      ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n)
    (hfin : {V : B.HPlace K F | V.1.valuation h ≠ 1}.Finite) :
    ∃ D : B.HDiv K F, B.IsDivOf K F h D := by
  have hsub : Function.support (ordAt (K := K) h) ⊆ {V : B.HPlace K F | V.1.valuation h ≠ 1} := by
    intro V hV h1
    apply hV
    obtain ⟨t0, ht0, n0, hn0⟩ := hex V
    have := ordAt_spec ht0 hn0 t0 ht0
    rw [h1] at this
    have e : V.1.valuation t0 ^ (0 : ℤ) = V.1.valuation t0 ^ ordAt h V := by
      rw [zpow_zero]; exact this
    exact (unif_zpow_inj V ht0 e).symm
  refine ⟨Finsupp.ofSupportFinite _ (hfin.subset hsub), fun V t ht => ?_⟩
  rw [Finsupp.ofSupportFinite_coe]
  obtain ⟨t0, ht0, n0, hn0⟩ := hex V
  exact ordAt_spec ht0 hn0 t ht

theorem div_unique (hex : ∀ V : B.HPlace K F, ∃ t : F, B.IsUnif V t) {h : F}
    {D D' : B.HDiv K F} (hD : B.IsDivOf K F h D) (hD' : B.IsDivOf K F h D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hex V
  exact unif_zpow_inj V ht ((hD V t ht).symm.trans (hD' V t ht))

theorem div_mul {h1 h2 : F} {D1 D2 : B.HDiv K F} (hD1 : B.IsDivOf K F h1 D1)
    (hD2 : B.IsDivOf K F h2 D2) : B.IsDivOf K F (h1 * h2) (D1 + D2) := fun V t ht => by
  rw [map_mul, hD1 V t ht, hD2 V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem div_inv {h : F} {D : B.HDiv K F} (hD : B.IsDivOf K F h D) :
    B.IsDivOf K F h⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

end HyperellipticPrincipalDivisors
end K
end PadicSections
