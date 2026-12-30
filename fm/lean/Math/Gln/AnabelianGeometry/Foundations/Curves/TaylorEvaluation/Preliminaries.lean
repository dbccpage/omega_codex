import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.Jets

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

open scoped Classical

theorem pointBelow_divisor_apply (z : F →ₐ[k] K₁) (P : HPlace k K₁) (h : VBs z P ≠ ⊤) (V : HPlace k F) :
    (VPt z P) V = if VBs z P = V.1 then 1 else 0 := by
  classical
  unfold VPt
  rw [dif_pos ⟨fun c => by rw [mem_placeBelow_iff, AlgHom.commutes]; exact P.2.1 c, h⟩]
  erw [Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Subtype.val h1) h2
  · exact absurd (Subtype.ext h2) h1
  · rfl

theorem sum_pointBelow_divisor_apply {N : ℕ} (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) (h : ∀ j, VBs (z j) P ≠ ⊤)
    (hd : ∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P) (V : HPlace k F) :
    (∑ j, VPt (z j) P) V = if ∃ j, VBs (z j) P = V.1 then 1 else 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp_rw [pointBelow_divisor_apply _ _ (h _)]
  split_ifs with hex
  · obtain ⟨j0, hj0⟩ := hex
    rw [Finset.sum_eq_single j0, if_pos hj0]
    · intro j _ hj
      rw [if_neg]; intro hjV; exact hd j j0 hj (hjV.trans hj0.symm)
    · intro h0; exact absurd (Finset.mem_univ j0) h0
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro hjV; exact hex ⟨j, hjV⟩

theorem moving_divisor_apply {N : ℕ} (n : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁)
    (W₁ : HDiv k F) (P : HPlace k K₁) (h : ∀ j, VBs (z j) P ≠ ⊤) (hy : VBs y P ≠ ⊤)
    (hd : ∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P) (V : HPlace k F) (hW : W₁ V = 0)
    (hy0 : V ≠ y₀) :
    (((n : ℤ) • ∑ j, VPt (z j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1 : HDiv k F)) V =
      (n : ℤ) * (if ∃ j, VBs (z j) P = V.1 then 1 else 0) + (if VBs y P = V.1 then 1 else 0) := by
  classical
  rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, sum_pointBelow_divisor_apply z P h hd V, pointBelow_divisor_apply y P hy V, hW,
    Finsupp.single_apply, if_neg (Ne.symm hy0)]
  simp

theorem valuation_zpow_pullback_point (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (z : F →ₐ[k] K₁)
    (w : HPlace k F) (D' : HDiv k K₁) (h : IsDivisorPullback z (Finsupp.single w 1) D') (P : HPlace k K₁)
    (T : K₁) (hT : IsUnif P T) :
    (VBs z P ≠ w.1 → P.1.valuation T ^ (D' P) = 1) ∧
      (∀ t, IsUnif w t → VBs z P = w.1 → P.1.valuation T ^ (D' P) = P.1.valuation (z t)) := by
  classical
  obtain ⟨h1, h2⟩ := h P T hT
  constructor
  · intro hne
    by_cases htop : VBs z P = ⊤
    · rw [h2 (fun V hV => V.2.2 (hV.trans htop)), zpow_zero]
    · obtain ⟨t, ht⟩ := hunifF (placeBelowAlong z P htop)
      have := h1 (placeBelowAlong z P htop) t rfl ht
      rw [Finsupp.single_apply, if_neg (fun h' => hne (by rw [h', placeBelowAlong_val])), zpow_zero] at this
      exact this.symm
  · intro t ht hw
    have := h1 w t hw.symm ht
    rw [Finsupp.single_apply, if_pos rfl, zpow_one] at this
    exact this.symm

theorem zpow_mul_sum_add_add {G : Type} [CommGroupWithZero G] {N : ℕ} (a : G) (ha : a ≠ 0) (n : ℕ)
    (e : Fin N → ℤ) (e1 e2 : ℤ) :
    a ^ ((n : ℤ) * ∑ j, e j + e1 + e2) = (∏ j, a ^ e j) ^ n * a ^ e1 * a ^ e2 := by
  have hs : ∀ s : Finset (Fin N), a ^ (∑ j ∈ s, e j) = ∏ j ∈ s, a ^ e j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ ha, ih]
  rw [zpow_add₀ ha, zpow_add₀ ha, mul_comm (n : ℤ), zpow_mul, hs, zpow_natCast]

theorem exists_D_ne_zero_of_finrank_eq_one (hΩ : Module.finrank F (KaehlerDifferential k F) = 1) :
    ∃ x : F, KaehlerDifferential.D k F x ≠ 0 := by
  by_contra h
  push Not at h
  have hspan := KaehlerDifferential.span_range_derivation k F
  have hbot : Submodule.span F (Set.range (KaehlerDifferential.D k F)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩; exact h x
  rw [hbot] at hspan
  have : Module.finrank F (KaehlerDifferential k F) = 0 := by
    rw [← finrank_top F, ← hspan, finrank_bot]
  omega

end G
end PadicSections

end
