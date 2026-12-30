import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.GenericFibre

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem chowForm_at_point_eq_linProd (hSP : PointsSpecialisationsForms.CurveSpecialisationProperties p) (hPLC : PointsSpecialisationsForms.LinearProductSpecializes p) {CC : Type} [Field CC] [IsAlgClosed CC]
    [Algebra ℂ_[p] CC] {n δ : ℕ} (θ : Fin n → CC) (hθ : AlgebraicIndependent ℂ_[p] θ) (Y : Fin δ → Fin n → CC)
    (hYi : ∀ i, Y i ≠ 0 ∧ ∑ j, θ j * Y i j = 0 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p (Y i)) = 1)
    (V : (Fin n → CC) → Prop) (hV : ∀ y, V y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : CC), y = la • Y i)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : CC) (hc : c ≠ 0)
    (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i)) (c0 : ℂ_[p]) (hc0 : c0 ≠ 0)
    (hsw : rename Sum.swap Ch = C c0 * Ch)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin n → Ω) :
    (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, V y ∧ ∀ y' : Fin n → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
      (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
        ∀ y' : Fin n → Ω, y' ≠ 0 →
          ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, V y0 ∧ Spec p y0 y')) := by
  classical
  have hY : ∀ i, Y i ≠ 0 := fun i => (hYi i).1
  have hS1 : ∀ y, V y → ∀ (y' t' w : Fin n → Ω), y' ≠ 0 → Spec p y y' → ∑ j, t' j * y' j = 0 →
      ∑ j, w j * y' j = 0 → aeval (Sum.elim t' w) Ch = 0 := by
    intro y hyV
    obtain ⟨hy0, i, la, rfl⟩ := (hV y).mp hyV
    have hla : la ≠ 0 := by rintro rfl; rw [zero_smul] at hy0; exact hy0 rfl
    have htr : Algebra.trdeg ℂ_[p] (L0.Rat p (la • Y i)) = 1 := by
      rw [rat_field_smul_eq _ _ hla]; exact (hYi i).2.2
    exact (hSP CC n _ hy0 htr).1 θ Ch hθ (by rw [sum_mul_smul_apply, (hYi i).2.1, mul_zero])
      (fun w hw => chowForm_vanishes_on_hyperplane θ Y Ch c hCh _ hy0 i la rfl w hw) Ω
  have hinf := infinite_padicComplex (p := p)
  refine ⟨⟨fun h0 => ?_, fun ⟨y, hyV, hy⟩ => ?_⟩, fun hne => ?_⟩
  · obtain ⟨m, τ, KF, KF2⟩ := exists_coordinate_basis_of_span (K := ℂ_[p]) t
    by_cases hex : ∃ i, ∀ b, ∑ j, algebraMap ℂ_[p] CC (τ b j) * Y i j = 0
    · obtain ⟨i, hi⟩ := hex
      refine ⟨Y i, (hV _).mpr ⟨hY i, i, 1, (one_smul _ _).symm⟩, fun y' hsp => KF2 y' fun b => ?_⟩
      have := hsp 1 (pointLinearForm (τ b)) (isHomogeneous_pointLinearForm _) (by rw [aeval_pointLinearForm]; exact hi b)
      rwa [aeval_pointLinearForm] at this
    · exfalso
      push Not at hex
      choose bi hbi using hex
      have hS3 := fun i => (hSP CC n (Y i) (hY i) (hYi i).2.2).2.2 (τ (bi i)) (hbi i)
      choose S hS using hS3
      have hCh0 : Ch ≠ 0 := ne_zero_of_substFirstVars_eq_prod θ Y hY c hc Ch hCh
      obtain ⟨w, hw0, hwq⟩ := exists_general_point_avoiding Ch hCh0 (Finset.univ.biUnion S)
      obtain ⟨c3, y3, hfac3, hy3⟩ := hPLC CC n δ θ c Y Ch hθ (fun i => ⟨hY i, (hYi i).2.1⟩) hCh ℂ_[p] w
      have hc3 : c3 ≠ 0 := by
        rintro rfl; apply hw0; rw [← chAt_eq_at p, hfac3, linProd_eq_C_mul_prod_linearForm, C_0, zero_mul]
      have h1 : aeval (Sum.elim t (fun j => algebraMap ℂ_[p] Ω (w j))) Ch = 0 := by
        rw [← eval_substFirstVars, ← chAt_eq_at p, h0, map_zero]
      rw [aeval_swap_eq_zero_iff (CC := CC) Ch c0 hc0 hsw, ← eval_substFirstVars, substFirstVars_algebraMap, ← chAt_eq_at p Ch w, hfac3, linProd_eq_C_mul_prod_linearForm,
        map_mul, map_C, map_prod] at h1
      simp only [map_pointLinearForm] at h1
      rw [eval_prod_lin] at h1
      have hc3' : algebraMap ℂ_[p] Ω c3 ≠ 0 := fun h =>
        hc3 ((map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective).mp h)
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hc3')
      have hb := KF (y3 i) hi (bi i)
      obtain ⟨q, hq, la, hla⟩ := hS i (y3 i) (hy3 i).2.1 hb
      have hq0 : q ≠ 0 := by rintro rfl; rw [smul_zero] at hla; exact (hy3 i).1 hla
      have hla0 : la ≠ 0 := by rintro rfl; rw [zero_smul] at hla; exact (hy3 i).1 hla
      have h2 := (hy3 i).2.2
      rw [hla, sum_mul_smul_apply] at h2
      exact hwq q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩) hq0
        ((mul_eq_zero.mp h2).resolve_left hla0)
  · obtain ⟨hy0, i0, la, rfl⟩ := (hV _).mp hyV
    have hla : la ≠ 0 := by rintro rfl; rw [zero_smul] at hy0; exact hy0 rfl
    have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
    rw [chAt_eq_at]
    apply MvPolynomial.funext
    intro x
    rw [map_zero, eval_substFirstVars, aeval_swap_eq_zero_iff (CC := CC) Ch c0 hc0 hsw t x]
    obtain ⟨c3, y3, hfac3, hy3⟩ := hPLC CC n δ θ c Y Ch hθ (fun i => ⟨hY i, (hYi i).2.1⟩) hCh Ω x
    rw [← eval_substFirstVars, ← chAt_eq_at p, hfac3, linProd_eq_C_mul_prod_linearForm, eval_prod_lin]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i0)
      (hy (y3 i0) (spec_smul_left _ _ (hy3 i0).2.1 la hla)))
  · obtain ⟨c2, y2, hfac, hy2⟩ := hPLC CC n δ θ c Y Ch hθ (fun i => ⟨hY i, (hYi i).2.1⟩) hCh Ω t
    have hc2 : c2 ≠ 0 := by rintro rfl; apply hne; rw [hfac, linProd_eq_C_mul_prod_linearForm, C_0, zero_mul]
    refine ⟨c2, y2, hfac, fun y' hy' => ⟨?_, ?_⟩⟩
    · rintro ⟨i, la, rfl⟩
      exact ⟨by rw [sum_mul_smul_apply, (hy2 i).2.2, mul_zero], Y i,
        (hV _).mpr ⟨hY i, i, 1, (one_smul _ _).symm⟩, spec_smul_right _ _ (hy2 i).2.1 la⟩
    · rintro ⟨ht, y0, hy0V, hsp⟩
      refine prod_lin_hyp c2 hc2 y2 (fun i => (hy2 i).1) y' hy' (fun w hw => ?_)
      rw [← eval_prod_lin, ← linProd_eq_C_mul_prod_linearForm, ← hfac, chAt_eq_at, eval_substFirstVars]
      exact hS1 y0 hy0V y' t w hy' hsp ht hw

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
