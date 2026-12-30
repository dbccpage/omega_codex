import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.FinitelyManyZeros
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem single_sub_single_apply_self {P x : HPlace k F} (N : ℤ) (hxP : x ≠ P) :
    (Finsupp.single P N - Finsupp.single x 1 : HDiv k F) x = -1 := by
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hxP, Finsupp.single_eq_same]; ring

theorem single_sub_single_sub_single_apply {P x y : HPlace k F} (N : ℤ) (hyP : y ≠ P) (hxy : x ≠ y) :
    (Finsupp.single P N - Finsupp.single x 1 - Finsupp.single y 1 : HDiv k F) y = -1 := by
  rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hyP,
    Finsupp.single_eq_of_ne (Ne.symm hxy), Finsupp.single_eq_same]; ring

theorem off_y {P x y V : HPlace k F} (N : ℤ) (hV : V ≠ y) :
    (Finsupp.single P N - Finsupp.single x 1 - Finsupp.single y 1 : HDiv k F) V =
      (Finsupp.single P N - Finsupp.single x 1 : HDiv k F) V := by
  rw [Finsupp.sub_apply (Finsupp.single P N - Finsupp.single x 1), Finsupp.single_eq_of_ne hV,
    sub_zero]

theorem single_sub_single_apply_of_ne {P x V : HPlace k F} (N : ℤ) (hV : V ≠ x) :
    (Finsupp.single P N - Finsupp.single x 1 : HDiv k F) V = (Finsupp.single P N : HDiv k F) V := by
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hV, sub_zero]

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_family_separating_places [IsAlgClosed k] (hF : IsFunField k F) :
    ∃ (n : ℕ) (G : Fin n → F) (E : Set (HPlace k F)), E.Finite ∧
      ∀ x y : HPlace k F, x ≠ y → x ∉ E → y ∉ E → ∃ i, ¬ HasCommonValue x y (G i) := by
  obtain ⟨⟨g0, hg0⟩, hunif, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hRR := PadicSections.O.riemannRochLargeDegree_of_canonicalDivisor PadicSections.V.CBaseT_base PadicSections.V.riemannRoch_form_divisor k F hF (g0 : ℤ) hg0
  obtain ⟨P⟩ := @Infinite.nonempty _ hinf
  have : FiniteDimensional k (LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) : HDiv k F)) :=
    (hg0.1 _).1
  let b := Module.finBasis k (LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) : HDiv k F))
  refine ⟨_, fun i => (b i : F), {P}, Set.finite_singleton P, ?_⟩
  intro x y hxy hxE hyE
  have hxP : x ≠ P := by simpa using hxE
  have hyP : y ≠ P := by simpa using hyE
  by_contra hall
  push Not at hall
  have hspan : ∀ z : LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) : HDiv k F),
      (z : F) ∈ CommonValueSubalgebra x y := by
    intro z
    have e : (z : F) = ∑ i, b.repr z i • (b i : F) := by
      have e0 := congrArg Subtype.val (b.sum_repr z)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e0
      exact e0.symm
    rw [e]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hall i) _
  have hd1 : HDiv.deg (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 : HDiv k F) =
      2 * g0 := by
    rw [PadicSections.V.CPMove_deg_sub, PadicSections.V.CPMove_deg_single, PadicSections.V.CPMove_deg_single, hdeg1, hdeg1]
    push_cast; ring
  have hd2 : HDiv.deg (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 -
      Finsupp.single y 1 : HDiv k F) = 2 * g0 - 1 := by
    rw [PadicSections.V.CPMove_deg_sub, hd1, PadicSections.V.CPMove_deg_single, hdeg1]
    push_cast; ring
  have : FiniteDimensional k (LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 -
      Finsupp.single y 1 : HDiv k F)) := (hg0.1 _).1
  have hf1 := (hg0.1 (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 : HDiv k F)).2
  have hr2 := hRR (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 -
      Finsupp.single y 1 : HDiv k F) (by rw [hd2])
  rw [hd1] at hf1
  rw [hd2] at hr2
  have hnle : ¬ LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 : HDiv k F) ≤
      LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) - Finsupp.single x 1 - Finsupp.single y 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨h, h1, h2⟩ := SetLike.not_le_iff_exists.1 hnle
  rw [PadicSections.V.CPMove_mem] at h1 h2
  have h0 : h ∈ LSp (Finsupp.single P (2 * (g0 : ℤ) + 1) : HDiv k F) := by
    rw [PadicSections.V.CPMove_mem]
    intro V t ht
    by_cases hV : V = x
    · subst hV
      have h3 := h1 V t ht
      rw [single_sub_single_apply_self _ hxP, neg_neg, zpow_one] at h3
      rw [Finsupp.single_eq_of_ne hxP, neg_zero, zpow_zero]
      exact h3.trans ht.1.le
    · have h3 := h1 V t ht
      rwa [single_sub_single_apply_of_ne _ hV] at h3
  have hx : x.1.valuation h < 1 := by
    obtain ⟨t, ht⟩ := hunif x
    have h3 := h1 x t ht
    rw [single_sub_single_apply_self _ hxP, neg_neg, zpow_one] at h3
    exact h3.trans_lt ht.1
  have hy : ¬ y.1.valuation h < 1 := by
    intro hlt
    apply h2
    intro V t ht
    by_cases hV : V = y
    · subst hV
      rw [single_sub_single_sub_single_apply _ hyP hxy, neg_neg, zpow_one]
      exact ht.2 h hlt
    · rw [off_y _ hV]; exact h1 V t ht
  obtain ⟨c, hcx, hcy⟩ := hspan ⟨h, h0⟩
  have hc : (0 : k) = c := value_at_place_unique₄ x (by simpa using hx) hcx
  subst hc
  exact hy (by simpa using hcy)

end G
end PadicSections
