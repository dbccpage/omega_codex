import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.PoissonSummation
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem exists_theta_vanishing_threshold (hG0 : G0) (hRR : RiemannRochForAdelicFamily) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka}
    {ψ : AddChar ka Om} (hFr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (V₀ : P ka K) (t : Kˣ) (ht : B.IsUnif V₀ (t : K))
    (Φ Φ' : PlaceIndexedVector ka K (Fin k) → Om) (D₁ D₁' : B.HDiv ka K) (hΦ : ∀ y, Φ y ≠ 0 → InV D₁ y)
    (hΦ' : ∀ x, AdV x → Φ' x ≠ 0 → InV D₁' x) (c₀ : Fam ka K k) (hc : IsAdelicFamily c₀) (r : ℤ) (hr : IsDeg c₀ r) :
    ∃ n₀ : ℤ, (∀ n ≤ -n₀, ∀ y, Φ (rv y (CentralElementAtPlace V₀ t n * c₀)) ≠ 0 → y = 0) ∧
      (∀ n, n₀ ≤ n → ∀ y, Φ' (mv (fun V => ((CentralElementAtPlace V₀ t n * c₀ : Fam ka K k) V)⁻¹.val) (cV y)) ≠ 0 → y = 0) := by
  have hdiv : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D := hFr.2.2.2.2.1.2.2.2.1
  have hG := hG0 ka K Om gen K0 om ψ k hFr
  have hR := hRR ka K Om gen K0 om ψ k hFr
  have had : IsAdelicFamily (dv c₀) := ad_dv_of_ad hc
  obtain ⟨d', hd', -⟩ := (hG.1 (dv c₀) (dv c₀) had had).2.1
  have hfin₁ : {y : Fin k → K | InV D₁ (mv (fun V => (c₀ V).val.transpose) (cV y) : PlaceIndexedVector ka K (Fin k))}.Finite := by
    have h := (hR (dv c₀) d' D₁ had hd').1
    have hf : Finite {y : Fin k → K // InV D₁ (mv (fun V => ((dv c₀ V)⁻¹ : GL (Fin k) K).val) (cV y) : PlaceIndexedVector ka K (Fin k))} :=
      Nat.finite_of_card_ne_zero h
    simp only [val_inv_dv_eq_transpose] at hf
    exact Set.finite_coe_iff.mp hf
  have hM₁ : ∀ y, ((c₀ V₀).val.transpose).mulVec y = 0 → y = 0 := by
    intro y h; rw [Matrix.mulVec_transpose] at h; exact (vecMul_generalLinearGroup_eq_zero_iff _ y).1 h
  obtain ⟨m₁, hm₁⟩ := eq_zero_of_scaled_mulVec_mem_lattice V₀ (t : K) ht hdiv _ hM₁ D₁ hfin₁
  have hfin₂ : {y : Fin k → K | InV D₁' (mv (fun V => (c₀ V)⁻¹.val) (cV y) : PlaceIndexedVector ka K (Fin k))}.Finite := by
    have h := (hR c₀ r D₁' hc hr).1
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero h)
  have hM₂ : ∀ y, ((c₀ V₀)⁻¹.val).mulVec y = 0 → y = 0 := by
    intro y h
    have e : (c₀ V₀).val.mulVec (((c₀ V₀)⁻¹.val).mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← e, h, Matrix.mulVec_zero]
  obtain ⟨m₂, hm₂⟩ := eq_zero_of_scaled_mulVec_mem_lattice V₀ (t : K) ht hdiv _ hM₂ D₁' hfin₂
  refine ⟨max (-m₁) (-m₂), fun n hn y hy => ?_, fun n hn y hy => ?_⟩
  · apply hm₁ n (by omega) y
    have h := hΦ _ hy
    rw [rv_eq_mv_transpose] at h
    convert h using 3
    funext V
    rw [centralElementAtPlace_mul_val, Matrix.transpose_smul]
  · apply hm₂ (-n) (by omega) y
    have hA : IsAdelicFamily ((CentralElementAtPlace V₀ t n * c₀ : Fam ka K k)⁻¹) := isAdelicFamily_inv (adelic_mul (isAdelicFamily_centralElementAtPlace V₀ t n) hc)
    have h := hΦ' _ (adV_mv_cV hA y) hy
    have hF : (fun V => PowerFactorAtPlace V₀ (t : K) (-n) V • (c₀ V)⁻¹.val) =
        (fun V => ((CentralElementAtPlace V₀ t n * c₀ : Fam ka K k) V)⁻¹.val) := by
      funext V
      show PowerFactorAtPlace V₀ (t : K) (-n) V • (c₀ V)⁻¹.val = (((CentralElementAtPlace V₀ t n * c₀ : Fam ka K k)⁻¹) V).val
      rw [centralElementAtPlace_mul_inv, centralElementAtPlace_mul_val]
      rfl
    rw [hF]
    exact h
end PadicSections.G.FunctionFieldLanglands.B2
