import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.Basic

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRochSpace_eq_bot_of_deg_neg (hF : IsFunField k F) {A : HDiv k F} (hA : A.deg < 0) : LSp A = ⊥ := by
  have h := V.finrank_riemannRochSpace_eq_zero_of_deg_neg₃ V.CBaseT_base K.riemann_roch_any_char hF A hA
  obtain ⟨g, hg⟩ := (V.CBaseT_base k F hF).1
  have := (hg.1 A).1
  exact Submodule.finrank_eq_zero.mp h

theorem divisor_deg_single₂ (hF : IsFunField k F) (x : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single x n) = n := by
  rw [V.CPMove_deg_single, (V.CBaseT_base k F hF).2.2.2.2.2.1 x]
  simp

theorem exists_genus_of_halfCanonical (hF : IsFunField k F) {BB : HDiv k F} (hBB : IsHalfCanonicalDivisor BB) :
    ∃ g : ℤ, (∀ D : HDiv k F, FiniteDimensional k (LSp D)) ∧
      (∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (2 • BB - D)) =
        D.deg + 1 - g) ∧ 0 ≤ g ∧ BB.deg = g - 1 := by
  obtain ⟨g, hg⟩ := hBB
  have h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1 := (V.CBaseT_base k F hF).2.2.2.1
  have e0 := (hg 0).2
  have e1 := (hg (2 • BB)).2
  rw [sub_zero, V.CPMove_deg_zero, h0] at e0
  have hd : HDiv.deg (2 • BB) = 2 * BB.deg := by rw [two_nsmul, V.CPMove_deg_add]; ring
  rw [sub_self, h0, hd] at e1
  refine ⟨g, fun D => (hg D).1, fun D => (hg D).2, ?_, ?_⟩
  · have : (0 : ℤ) ≤ Module.finrank k (LSp (2 • BB)) := Nat.cast_nonneg _
    omega
  · omega

theorem finrank_riemannRochSpace_of_lt_deg₂ (hF : IsFunField k F) {BB : HDiv k F} {g : ℤ}
    (hRR : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (2 • BB - D)) =
        D.deg + 1 - g) (hBBd : BB.deg = g - 1) (D : HDiv k F) (hD : 2 * g - 2 < D.deg) :
    (Module.finrank k (LSp D) : ℤ) = D.deg + 1 - g := by
  have hz : LSp (2 • BB - D) = ⊥ := by
    apply riemannRochSpace_eq_bot_of_deg_neg hF
    rw [V.CPMove_deg_sub, two_nsmul, V.CPMove_deg_add]
    omega
  have := hRR D
  rw [hz, finrank_bot] at this
  simpa using this

theorem finite_basePoints (hF : IsFunField k F) {X : HDiv k F} (hX : LSp X ≠ ⊥) :
    ∃ S : Finset (HPlace k F), ∀ x, x ∉ S → LSp (X - Finsupp.single x 1) < LSp X := by
  obtain ⟨a, ha0, ha⟩ := riemannRochSpace_ne_bot_iff.1 hX
  obtain ⟨A, hA⟩ := (V.CBaseT_base k F hF).2.2.1 a ha0
  refine ⟨(A + X).support, fun x hx => ?_⟩
  rw [Finsupp.notMem_support_iff] at hx
  refine lt_of_le_of_ne (K.riemannRochSpace_mono₈ (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))) ?_
  intro heq
  have hmem : a ∈ LSp (X - Finsupp.single x 1) := by
    rw [heq]; exact (K.mem_riemannRochSpace_iff_inL₇ X a).2 ha
  rw [K.mem_riemannRochSpace_iff_inL₇] at hmem
  obtain ⟨t, ht⟩ := (V.CBaseT_base k F hF).2.1 x
  have h1 := (valuation_le_uniformizer_zpow_iff hA _ x t ht).1 (hmem x t ht)
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at h1 hx
  omega

end

end G
end PadicSections
