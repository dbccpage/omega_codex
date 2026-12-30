import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalingVanishing
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem centralElementAtPlace_mul_val (V₀ : P ka K) (t : Kˣ) (m : ℤ) (x : Fam ka K k) (V : P ka K) :
    ((CentralElementAtPlace V₀ t m * x : Fam ka K k) V).val = PowerFactorAtPlace V₀ (t : K) m V • (x V).val := by
  by_cases hV : V = V₀
  · subst hV
    simp only [Pi.mul_apply, CentralElementAtPlace, Pi.mulSingle_eq_same, PowerFactorAtPlace, Units.val_mul, if_true]
    show Matrix.scalar (Fin k) ((t ^ m : Kˣ) : K) * (x V).val = _
    rw [Units.val_zpow_eq_zpow_val, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  · simp [CentralElementAtPlace, PowerFactorAtPlace, hV]

theorem centralElementAtPlace_mul_inv (V₀ : P ka K) (t : Kˣ) (m : ℤ) (x : Fam ka K k) :
    (CentralElementAtPlace V₀ t m * x)⁻¹ = CentralElementAtPlace V₀ t (-m) * x⁻¹ := by
  have h1 : (CentralElementAtPlace V₀ t m : Fam ka K k)⁻¹ = CentralElementAtPlace V₀ t (-m) :=
    inv_eq_of_mul_eq_one_right (by rw [centralElementAtPlace_add, add_neg_cancel, centralElementAtPlace_zero])
  rw [mul_inv_rev, h1, ← centralElementAtPlace_mul_comm]

theorem finsum_eq_zero_term_add_finsum_ne_zero (F : (Fin k → K) → Om) (hF : {y | F y ≠ 0}.Finite) :
    ∑ᶠ y, F y = F 0 + ∑ᶠ (y) (_ : y ≠ 0), F y := by
  have h : ∀ y, F y = (if y = 0 then F y else 0) + ∑ᶠ (_ : y ≠ 0), F y := by
    intro y; rw [finsum_eq_if]; by_cases hy : y = 0 <;> simp [hy]
  rw [finsum_congr h, finsum_add_distrib]
  · rw [finsum_eq_single _ 0 (fun x hx => by simp [hx])]; simp
  · exact (Set.finite_singleton (0 : Fin k → K)).subset fun y hy => by
      by_contra h0; exact hy (by simp [show y ≠ 0 from h0])
  · exact hF.subset fun y hy => by
      intro h0; apply hy; show ∑ᶠ (_ : y ≠ 0), F y = 0; rw [finsum_eq_if]; simp [h0]

theorem theta_poisson_summation (hPO : AdelicPoissonSummation₂) (hVC : AdelicVectorChangeOfVariables) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka}
    {ψ : AddChar ka Om} (hFr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (Φ Φ' : PlaceIndexedVector ka K (Fin k) → Om) (hFT : FT om ψ gen Φ Φ') (g : Fam ka K k) (hg : IsAdelicFamily g) (d : ℤ) (hd : IsDeg g d) :
    {y | Φ (rv y g) ≠ 0}.Finite ∧
      ∑ᶠ y, Φ (rv y g) = (Nat.card ka : Om) ^ d * ∑ᶠ y, Φ' (mv (fun V => (g V)⁻¹.val) (cV y)) := by
  obtain ⟨D, hD, hDv⟩ := hd
  have hVC' := hVC ka K Om gen K0 om ψ k hFr (Fin k) Φ Φ' (fun V => (g V).val.transpose)
    (fun V => (g V)⁻¹.val.transpose) D hFT
    (fun V => by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ext i j; simp [Matrix.one_apply, eq_comm])
    (fun i => ⟨fun j => entry_mem_adeles_of_isAdelicFamily hg j i, fun j => entry_mem_adeles_of_isAdelicFamily (isAdelicFamily_inv hg) j i⟩)
    (fun V t ht => by have h := hDv V t ht; rw [← Matrix.det_transpose] at h; convert h using 3)
  obtain ⟨-, hPO2⟩ := hPO ka K Om gen K0 om ψ k hFr (Fin k) (fun y => Φ (mv (fun V => (g V).val.transpose) y))
  obtain ⟨-, -, hfin, hsum⟩ := hPO2 _ hVC'
  simp only [Matrix.transpose_transpose, ← rv_eq_mv_transpose] at hfin hsum
  refine ⟨hfin.subset fun y hy => Or.inl hy, ?_⟩
  rw [hsum, hD, mul_finsum]
end PadicSections.G.FunctionFieldLanglands.B2
