import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.NormVanishingOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb]

theorem valuation_eq_of_isUnif (V : HPlace k Fb) {s t : Fb} (hs : IsUnif V s) (ht : IsUnif V t) :
    V.1.valuation s = V.1.valuation t := le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

open Classical in
theorem sum_single_one_apply_eq_zero_of_ne {g : ℕ} (W : Fin g → HPlace k Fb) (V : HPlace k Fb) (hV : ∀ j, W j ≠ V) :
    (∑ j, Finsupp.single (W j) (1 : ℤ)) V = 0 := by
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finsupp.single_apply, if_neg (hV j)]

theorem valuation_div_le_one_of_mem_lSp {n g : ℕ} (W : Fin g → HPlace k Fb) (Gb : HDiv k Fb) (f0 h : Fb)
    (hdiv : IsDivOf k Fb f0 (n • ∑ i, Finsupp.single (W i) (1 : ℤ) - Gb)) (hh : h ∈ LSp Gb)
    (V : HPlace k Fb) (t : Fb) (ht : IsUnif V t) (hV : (∑ i, Finsupp.single (W i) (1 : ℤ)) V = 0) :
    V.1.valuation (h / f0) ≤ 1 := by
  have h1 := inL_of_mem_LSp₂ hh V t ht
  have h2 := hdiv V t ht
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, hV, smul_zero, zero_sub] at h2
  have ht0 := Voc_unif_ne_zero V ht
  rw [map_div₀, h2]
  rw [div_le_iff₀ (zpow_pos (zero_lt_iff.2 ht0) _), one_mul]
  exact h1

theorem mem_lSp_sum_single_of_regular_off {tb : Fb} {g : ℕ} (W : Fin g → HPlace k Fb) (ta : Fin g → k)
    (hta : Function.Injective ta) (hW : ∀ i, IsUnif (W i) (tb - algebraMap k Fb (ta i))) (x : Fb)
    (hpole : ∀ i, (W i).1.valuation x ≤ (W i).1.valuation (tb - algebraMap k Fb (ta i)) ^ (-1 : ℤ))
    (hreg : ∀ V : HPlace k Fb, (∀ j, W j ≠ V) → ∀ t, IsUnif V t → V.1.valuation x ≤ 1) :
    x ∈ LSp (∑ i, Finsupp.single (W i) (1 : ℤ)) := by
  classical
  apply mem_of_InL
  intro V t ht
  by_cases hV : ∃ i, W i = V
  · obtain ⟨i, rfl⟩ := hV
    rw [sum_single_one_apply_eq_ite W ta hta hW i (W i) (hW i).1, if_pos rfl,
      ← valuation_eq_of_isUnif (W i) (hW i) ht]
    exact hpole i
  · push Not at hV
    rw [sum_single_one_apply_eq_zero_of_ne W V hV, neg_zero, zpow_zero]
    exact hreg V hV t ht

end G
end PadicSections
