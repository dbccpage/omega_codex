import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.HeightOfMultiples

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem definedOverCurve_sub₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y y' : T.M}
    (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T τ y') : IsAlgebraicOverSimpleExtension k T τ (y - y') := by
  intro a ha
  have h1 := hT.o5d y y' ha
  rw [← IntermediateField.mem_toSubfield, IntermediateField.sup_toSubfield] at h1
  have h2 : (T.fl y).toSubfield ⊔ (T.fl y').toSubfield ≤
      (algebraicClosure (IntermediateField.adjoin k {τ}) Ω).toSubfield := by
    refine sup_le ?_ ?_
    · intro b hb; exact mem_algebraicClosure_iff.2 (hy b hb)
    · intro b hb; exact mem_algebraicClosure_iff.2 (hy' b hb)
  exact mem_algebraicClosure_iff.1 (h2 h1)

theorem definedOverCurve_zero₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y : T.M}
    (hy : IsAlgebraicOverSimpleExtension k T τ y) : IsAlgebraicOverSimpleExtension k T τ 0 := by
  have := definedOverCurve_sub₂ hT hy hy; rwa [sub_self] at this

theorem definedOverCurve_neg₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y : T.M}
    (hy : IsAlgebraicOverSimpleExtension k T τ y) : IsAlgebraicOverSimpleExtension k T τ (-y) := by
  have := definedOverCurve_sub₂ hT (definedOverCurve_zero₂ hT hy) hy; rwa [zero_sub] at this

theorem definedOverCurve_add₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y y' : T.M}
    (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T τ y') : IsAlgebraicOverSimpleExtension k T τ (y + y') := by
  have := definedOverCurve_sub₂ hT hy (definedOverCurve_neg₂ hT hy'); rwa [sub_neg_eq_add] at this

theorem definedOverCurve_nsmul₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y : T.M}
    (hy : IsAlgebraicOverSimpleExtension k T τ y) (n : ℕ) : IsAlgebraicOverSimpleExtension k T τ (n • y) := by
  induction n with
  | zero => rw [zero_smul]; exact definedOverCurve_zero₂ hT hy
  | succ n ih => rw [succ_nsmul]; exact definedOverCurve_add₂ hT ih hy

theorem ht_zero (hHt : HeightStatement) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {τ : Ω} (hτ : Transcendental k τ) {y : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) : ht k T τ 0 = 0 := by
  have h0 := definedOverCurve_zero₂ hT hy
  have := (hHt p K k Ω hp hU h T hT τ hτ 0 0 h0 h0).2.2.2.2.1
  simp only [add_zero, sub_zero] at this
  linarith

theorem ht_nsmul (hHt : HeightStatement) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {τ : Ω} (hτ : Transcendental k τ) {y : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (n : ℕ) :
    ht k T τ (n • y) = (n : ℚ) ^ 2 * ht k T τ y := by
  have key : ∀ n : ℕ, ht k T τ (n • y) = (n : ℚ) ^ 2 * ht k T τ y ∧
      ht k T τ ((n + 1) • y) = ((n + 1 : ℕ) : ℚ) ^ 2 * ht k T τ y := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [zero_smul, ht_zero hHt hp hU hT hτ hy]; simp
      · simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := (hHt p K k Ω hp hU h T hT τ hτ ((n + 1) • y) y (definedOverCurve_nsmul₂ hT hy _) hy).2.2.2.2.1
      have e1 : (n + 1) • y + y = (n + 1 + 1) • y := (succ_nsmul y (n + 1)).symm
      have e2 : (n + 1) • y - y = n • y := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2, ih.1, ih.2] at e
      push_cast at e ⊢
      linarith
  exact (key n).1

end PadicSections.G.HeightOfMultiples
