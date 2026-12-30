import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.SpecializationLemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.ConstantPointHeightZero
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.TranscendentalAlgebraicClosure

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

set_option synthInstance.maxHeartbeats 400000 in
theorem fieldOfPoint_le_of_isAlgebraic_adjoin (hBc : JacobianBaseChange₂) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) {p : ℕ}
    {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (X : T.M) (hpX : T.fl (p • X) ≤ L)
    (M : IntermediateField K Ω) (hM : IsAlgClosedFiniteTrdeg M) (hLM : L ≤ M) (τ : Ω)
    (halg : ∀ a ∈ T.fl X, IsAlgebraic (IntermediateField.adjoin M {τ}) a) : T.fl X ≤ M := by
  have hMac : IsAlgClosed M := hM.1
  by_cases hτ : IsAlgebraic M τ
  · intro a ha
    have : Algebra.IsAlgebraic M (IntermediateField.adjoin M {τ}) :=
      IntermediateField.isAlgebraic_adjoin_simple hτ.isIntegral
    exact mem_of_isAlgebraic_of_isAlgClosed M a (IsAlgebraic.restrictScalars_of_isIntegral M (halg a ha))
  have hτ' : Transcendental M τ := hτ
  obtain ⟨hT', hU'⟩ := hBc p K k Ω hp hU h T hT M hM.2
  set k' := algebraicClosure M Ω
  set T' := Bcd T M
  set X' : T'.M := X with hX'
  have hτk : Transcendental k' τ := transcendental_algebraicClosure_of_transcendental₂ τ hτ'
  have hle : (IntermediateField.adjoin M {τ}).toSubalgebra ≤
      ((IntermediateField.adjoin k' {τ}).restrictScalars M).toSubalgebra := by
    intro z hz
    have : IntermediateField.adjoin M {τ} ≤ (IntermediateField.adjoin k' {τ}).restrictScalars M := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact IntermediateField.mem_adjoin_simple_self k' w
    exact this hz
  have halg' : ∀ a ∈ T.fl X, IsAlgebraic (IntermediateField.adjoin k' {τ}) a := by
    intro a ha
    have h1 : IsAlgebraic (IntermediateField.adjoin M {τ}).toSubalgebra a := halg a ha
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  have hsub : ∀ n : ℕ, T'.fl (n • X') ≤
      ((algebraicClosure (IntermediateField.adjoin k' {τ}) Ω).restrictScalars k').restrictScalars M := by
    intro n
    show IntermediateField.adjoin M (T.fl (n • X) : Set Ω) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, IntermediateField.mem_restrictScalars]
    exact (mem_algebraicClosure_iff).2 (halg' a (fieldOfPoint_nsmul_le T hT X n ha))
  have hOv : ∀ n : ℕ, PadicSections.G.ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k' T' τ (n • X') := by
    intro n a ha
    have := hsub n ha
    rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_restrictScalars] at this
    exact (mem_algebraicClosure_iff).1 this
  have hHt' := fun y y' hy hy' => hHt p M k' Ω hp hU' h T' hT' τ hτk y y' hy hy'
  set q : ℕ → ℚ := fun n => PadicSections.G.ZarhinThetaJacobians.ht k' T' τ (n • X') with hq
  have hq0 : q 0 = 0 := by
    have := (hHt' (0 • X') (0 • X') (hOv 0) (hOv 0)).2.2.2.2.1
    rw [show (0 • X' + 0 • X' : T'.M) = 0 • X' by simp,
      show (0 • X' - 0 • X' : T'.M) = 0 • X' by simp] at this
    show PadicSections.G.ZarhinThetaJacobians.ht k' T' τ (0 • X') = 0
    linarith
  have hqs : ∀ n, q (n + 2) + q n = 2 * q (n + 1) + 2 * q 1 := by
    intro n
    have := (hHt' ((n + 1) • X') (1 • X') (hOv _) (hOv _)).2.2.2.2.1
    have e1 : (n + 1) • X' + 1 • X' = (n + 2) • X' := by rw [← add_smul]
    have e2 : (n + 1) • X' - 1 • X' = n • X' := by rw [succ_nsmul, one_smul, add_sub_cancel_right]
    rw [e1, e2] at this
    show PadicSections.G.ZarhinThetaJacobians.ht k' T' τ ((n + 2) • X') + PadicSections.G.ZarhinThetaJacobians.ht k' T' τ (n • X') =
      2 * PadicSections.G.ZarhinThetaJacobians.ht k' T' τ ((n + 1) • X') + 2 * PadicSections.G.ZarhinThetaJacobians.ht k' T' τ (1 • X')
    linarith
  have hsq := eq_sq_mul_of_second_difference q hq0 hqs p
  have hcl' : IsAlgClosedFiniteTrdeg (k0 M k' Ω) := baseConstantField_closed hU'
  have hpk : T'.fl (p • X') ≤ k0 M k' Ω := by
    show IntermediateField.adjoin M (T.fl (p • X) : Set Ω) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    have hzM : z ∈ M := hLM (hpX hz)
    refine ⟨algebraMap M k' ⟨z, hzM⟩, ?_⟩
    show algebraMap k' Ω (algebraMap M k' ⟨z, hzM⟩) = z
    rw [← IsScalarTower.algebraMap_apply]; rfl
  obtain ⟨lam, hlam, hFx⟩ := hT'.o6b (k0 M k' Ω) hcl' (p • X') hpk
  obtain ⟨hOvY, hhtY⟩ := height_eq_zero_of_constant_point hHt hS0a hS0b hC0 hp hU' T' hT' τ hτk (p • X' + lam) hFx
  have hqp : q p = 0 := by
    have := (hHt' (p • X') (p • X' + lam) (hOv p) hOvY).2.2.2.1
      (by rw [sub_add_cancel_left]; exact T'.Λ.neg_mem hlam)
    show PadicSections.G.ZarhinThetaJacobians.ht k' T' τ (p • X') = 0
    rw [this, hhtY]
  have hq1 : q 1 = 0 := by
    rw [hqp] at hsq
    have hp0 : ((p : ℚ)) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    exact (mul_eq_zero.1 hsq.symm).resolve_left hp0
  have hOv1 : PadicSections.G.ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k' T' τ X' := by have := hOv 1; rwa [one_smul] at this
  have hht : PadicSections.G.ZarhinThetaJacobians.ht k' T' τ X' = 0 := by
    have := hq1; simp only [hq, one_smul] at this; exact this
  have hX := (hHt' X' X' hOv1 hOv1).2.2.1 hht
  intro a ha
  have ha' : a ∈ T'.fl X' := IntermediateField.subset_adjoin M _ ha
  obtain ⟨c, hc⟩ := hX ha'
  apply mem_of_isAlgebraic_of_isAlgClosed M a
  rw [← hc]
  exact (mem_algebraicClosure_iff).1 c.2

end PadicSections.G.Mv
