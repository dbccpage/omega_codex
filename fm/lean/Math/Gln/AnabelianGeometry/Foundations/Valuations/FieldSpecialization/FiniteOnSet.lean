import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FieldSpecialization.IntegralRoot
import Gln.AnabelianGeometry.Foundations.Valuations.FieldSpecialization.TranscendenceBasisExtension

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorThirteenthStatement_holds : PlaceDivisorThirteenthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU L L₀ r t S hL hL₀ hinf ht h0S
  obtain ⟨B, htB, -, hBi, halg⟩ := exists_finite_algebraicIndepOn_extension (L := L) t S ht
  let x : B → Ω := fun i => (i : Ω)
  have hx : AlgebraicIndependent L x := hBi
  have hRB : Set.range x = B := Subtype.range_coe
  have halg' : ∀ a ∈ S, IsAlgebraic (Algebra.adjoin L (Set.range x)) a := by
    rw [hRB]; exact halg
  choose! q hq0 hqa using halg'
  let D : (Algebra.adjoin L (Set.range x)) := ∏ a ∈ S, (q a).leadingCoeff * (q a).trailingCoeff
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha =>
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 (hq0 a ha))
      (mt Polynomial.trailingCoeff_eq_zero.1 (hq0 a ha))
  let P : MvPolynomial B L := hx.aevalEquiv.symm D
  have hP : P ≠ 0 := by
    intro h; apply hD
    have := congrArg hx.aevalEquiv h
    simpa [P] using this
  let T : Set L := {c | (c : Ω) ∈ L₀}
  have hT : T.Infinite := by
    refine Set.Infinite.of_image (fun c : L => (c : Ω)) ?_
    refine hinf.mono ?_
    intro y hy
    exact ⟨⟨y, hL₀ hy⟩, hy, rfl⟩
  obtain ⟨c, hcT, hcP⟩ := exists_eval_ne_zero_of_infinite_set T hT P hP
  let τ₀ : (Algebra.adjoin L (Set.range x)) →+* Ω := (algebraMap L Ω).comp
    ((MvPolynomial.eval c).comp (hx.aevalEquiv.symm : (Algebra.adjoin L (Set.range x)) →+* MvPolynomial B L))
  have hτ : ∀ y : (Algebra.adjoin L (Set.range x)), τ₀ y = algebraMap L Ω (MvPolynomial.eval c (hx.aevalEquiv.symm y)) :=
    fun _ => rfl
  obtain ⟨s, hs1, hs2⟩ := ringHomExtendsToSpecialization_holds Ω (Algebra.adjoin L (Set.range x)).toSubring L.toSubfield τ₀ hL.1 (fun y => (MvPolynomial.eval c (hx.aevalEquiv.symm y)).2)
  have hR : ∀ y ∈ (Algebra.adjoin L (Set.range x)).toSubring, y ∈ s.w := fun y hy => (hs1 ⟨y, hy⟩).1
  have hρ : ∀ (y : (Algebra.adjoin L (Set.range x))) (h : (y : Ω) ∈ s.w), s.ρ ⟨y, h⟩ = τ₀ y := fun y _ => (hs1 y).2
  have hτD : τ₀ D ≠ 0 := by
    rw [hτ]; exact (map_ne_zero _).2 hcP
  have hfac : ∀ a ∈ S, τ₀ (q a).leadingCoeff ≠ 0 ∧ τ₀ (q a).trailingCoeff ≠ 0 := by
    intro a ha
    have h := hτD
    simp only [D, map_prod, map_mul] at h
    rw [Finset.prod_ne_zero_iff] at h
    exact mul_ne_zero_iff.1 (h a ha)
  refine ⟨s, ?_, ?_, ?_, fun a b h => hs2 a b h⟩
  · intro c' hc'
    have h := hs1 (algebraMap L (Algebra.adjoin L (Set.range x)) ⟨c', hc'⟩)
    have e : τ₀ (algebraMap L (Algebra.adjoin L (Set.range x)) ⟨c', hc'⟩) = c' := by
      rw [hτ]; simp
    rw [e] at h; exact h
  · intro j
    let i : B := ⟨t j, htB ⟨j, rfl⟩⟩
    refine ⟨(c i : Ω), hcT i, ?_⟩
    have h := hs1 ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have e : τ₀ ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = c i := by
      rw [hτ]
      have e2 : hx.aevalEquiv.symm ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = MvPolynomial.X i := by
        rw [AlgEquiv.symm_apply_eq]
        apply Subtype.ext
        show x i = algebraMap _ Ω (hx.aevalEquiv (MvPolynomial.X i))
        rw [hx.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
      rw [e2, MvPolynomial.eval_X]; rfl
    rw [e] at h; exact h
  · intro a ha
    have ha0 : a ≠ 0 := fun h => h0S (h ▸ ha)
    have ha1 : a ∈ s.w := mem_valuationRing_of_root_of_leadingCoeff_unit s _ hR (q a) a (hqa a ha) (by
      have := hρ (q a).leadingCoeff (hR _ (q a).leadingCoeff.2)
      rw [this]; exact (hfac a ha).1)
    have hrev : Polynomial.aeval a⁻¹ (q a).reverse = 0 := by
      let _ := invertibleOfNonzero ha0
      rw [Polynomial.aeval_def, ← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff,
        ← Polynomial.aeval_def]
      exact hqa a ha
    have ha2 : a⁻¹ ∈ s.w := mem_valuationRing_of_root_of_leadingCoeff_unit s _ hR (q a).reverse a⁻¹ hrev (by
      have := hρ (q a).reverse.leadingCoeff (hR _ (q a).reverse.leadingCoeff.2)
      rw [this, Polynomial.reverse_leadingCoeff]; exact (hfac a ha).2)
    refine ⟨s.ρ ⟨a, ha1⟩, ?_, ha1, rfl⟩
    intro hb
    have e : (⟨a, ha1⟩ : s.w) * ⟨a⁻¹, ha2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    have h3 := congrArg s.ρ e
    rw [map_mul, map_one, hb, zero_mul] at h3
    exact zero_ne_one h3

end PadicSections.G.ThetaVarieties
