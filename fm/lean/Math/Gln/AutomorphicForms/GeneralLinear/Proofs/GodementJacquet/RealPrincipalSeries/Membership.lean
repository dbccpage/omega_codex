import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealPrincipalSeries.FiniteVectors

open Matrix MeasureTheory
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace

section
variable {n : ℕ}

theorem eq_one_or_neg_one_of_norm_eq_one {t : ℝˣ} (h : ‖t.val‖ = 1) : t.val = 1 ∨ t.val = -1 := by
  rw [Real.norm_eq_abs] at h
  exact (abs_eq zero_le_one).mp h

theorem inv_eq_self_of_norm_eq_one {t : ℝˣ} (h : ‖t.val‖ = 1) : (t.val)⁻¹ = t.val := by
  rcases eq_one_or_neg_one_of_norm_eq_one h with h1 | h1 <;> rw [h1] <;> norm_num

theorem tinv_dg_eq_dg_of_norm_eq_one (t : Fin n → ℝˣ) (ht : ∀ i, ‖(t i).val‖ = 1) : transposeInverse₃ (dg t) = dg t := by
  apply Units.ext
  show (diagonal fun i => ((t i)⁻¹ : ℝˣ).val)ᵀ = diagonal fun i => (t i).val
  rw [diagonal_transpose]
  congr 1
  funext i
  rw [Units.val_inv_eq_inv_val, inv_eq_self_of_norm_eq_one (ht i)]

theorem chi1_eq_pow_of_norm_eq_one (c : ℕ × ℂ) {t : ℝˣ} (h : ‖t.val‖ = 1) : realQuasiCharacter₂ c t = ((t.val : ℂ)) ^ c.1 := by
  rcases eq_one_or_neg_one_of_norm_eq_one h with h1 | h1 <;> simp [realQuasiCharacter₂, h1]

theorem uni_one : Uni (1 : GL (Fin n) ℝ) := fun a b _ => by simp [Matrix.one_apply]

theorem apply_dg_mul_eq_prod_pow_of_norm_eq_one (c : ℕ → ℕ × ℂ) {F : GL (Fin n) ℝ → ℂ} (hF : Ind (fun i => realQuasiCharacter₂ (c i)) F) (t : Fin n → ℝˣ)
    (ht : ∀ i, ‖(t i).val‖ = 1) (g : GL (Fin n) ℝ) :
    F (dg t * g) = (∏ i : Fin n, ((t i).val : ℂ) ^ (c i).1) * F g := by
  have h := hF 1 t g uni_one
  rw [one_mul] at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ht i, Real.one_rpow]
  dsimp only
  rw [chi1_eq_pow_of_norm_eq_one _ (ht i)]
  simp

theorem ga_mul_orthogonal_right {κ : GL (Fin n) ℝ} (h : transposeInverse₃ κ = κ) (x : Matrix (Fin n) (Fin n) ℝ) :
    ga (of.symm (x * κ.val) : Mx n ℝ) = ga (of.symm x : Mx n ℝ) := by
  change Real.exp (-Real.pi * LocalTestFunctionsRealPlace.sq (of.symm (x * κ.val) : Mx n ℝ)) =
    Real.exp (-Real.pi * LocalTestFunctionsRealPlace.sq (of.symm x : Mx n ℝ))
  rw [sq_tr, sq_tr, Equiv.apply_symm_apply, Equiv.apply_symm_apply, transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, ← orth_inv h, Matrix.mul_assoc x, κ.val_inv, Matrix.mul_one]

theorem mem_field (hwl : InverseTransposeLongWeylRules) (hr2 : St_r2) (hlcR : St_lcR) (hext : St_ext) (c : ℕ → ℕ × ℂ)
    (Ψ : Mx n ℝ → ℂ) (hΨ : Ψ ∈ PolynomialGaussianFunctions n) (F : GL (Fin n) ℝ → ℂ) (hF : Ind (fun i => realQuasiCharacter₂ (c i)) F)
    (hsp : (fun κ : OO n => F κ) ∈ Submodule.span ℂ {u | ∃ x, u = fun κ : OO n => lt κ.1⁻¹ Ψ x}) :
    F ∈ PolynomialPrincipalSeries hext n c := by
  let PO : Submodule ℂ (OO n → ℂ) :=
    { carrier := {u | ∃ P : MvPolynomial (Fin n × Fin n) ℂ, ∀ κ : OO n, u κ = evM P κ.1.val}
      add_mem' := by
        rintro u v ⟨P, hP⟩ ⟨Q, hQ⟩
        exact ⟨P + Q, fun κ => by simp [evM, hP κ, hQ κ]⟩
      zero_mem' := ⟨0, fun κ => by simp [evM]⟩
      smul_mem' := by
        rintro a u ⟨P, hP⟩
        exact ⟨a • P, fun κ => by simp [evM, hP κ]⟩ }
  obtain ⟨P0, hP0⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 hΨ
  have hle : Submodule.span ℂ {u | ∃ x, u = fun κ : OO n => lt κ.1⁻¹ Ψ x} ≤ PO := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨W, -, hB⟩ := poly_left (MvPolynomial.rename Prod.swap P0)
    obtain ⟨B, -, e⟩ := hB (of x)ᵀ
    refine ⟨(ga x : ℂ) • B, fun κ => ?_⟩
    have hκ : transposeInverse₃ κ.1 = κ.1 := (hlcR.1 n κ.1).mp κ.2
    have hκi : transposeInverse₃ κ.1⁻¹ = κ.1⁻¹ := (hlcR.1 n _).mp (inv_mem κ.2)
    have hev : ev P0 (of.symm ((κ.1⁻¹).val * of x)) = ev B κ.1.val := by
      rw [← e κ.1.val, ev_swap]
      congr 1
      funext a b
      simp only [of_symm_apply, mul_apply, transpose_apply, of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (κ.1⁻¹).val a j = κ.1.val j a := by
        show κ.1.inv a j = _
        rw [orth_inv hκ]; rfl
      rw [this, mul_comm]
      rfl
    calc lt κ.1⁻¹ Ψ x = ev P0 (of.symm ((κ.1⁻¹).val * of x)) * (ga (of.symm ((κ.1⁻¹).val * of x)) : ℂ) := hP0 _
      _ = ev B κ.1.val * (ga x : ℂ) := by rw [hev, ga_orthogonal_mul_left hκi]
      _ = evM ((ga x : ℂ) • B) κ.1.val := by
        change _ = MvPolynomial.eval (fun p => ((κ.1.val p.1 p.2 : ℝ) : ℂ)) ((ga x : ℂ) • B)
        rw [MvPolynomial.smul_eval, mul_comm]
        rfl
  obtain ⟨P, hP⟩ := (hle hsp : ∃ P : MvPolynomial (Fin n × Fin n) ℂ, ∀ κ : OO n, F κ = evM P κ.1.val)
  have hP' : ∀ o, transposeInverse₃ o = o → F o = evM P o.val := fun o ho => hP ⟨o, (hlcR.1 n o).mpr ho⟩
  have hSg : HasDiagonalSignType (fun i => (c i).1) (fun o => evM P o.val) := by
    intro t o ht ho
    have hd : transposeInverse₃ (dg t * o) = dg t * o := by rw [((hwl ℝ n).1 _ _).1, tinv_dg_eq_dg_of_norm_eq_one t ht, ho]
    show evM P (dg t * o).val = _ * evM P o.val
    rw [← hP' _ hd, ← hP' _ ho]
    exact apply_dg_mul_eq_prod_pow_of_norm_eq_one c hF t ht o
  obtain ⟨f, hfV, hfo⟩ := (hext n c).2.2.2 P hSg
  have hFf : F = f := ind_ext hr2 hF hfV.1 (fun o ho => by rw [hP' o ho, hfo o ho])
  exact ⟨hFf ▸ hfV, P, hP'⟩

end
end GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
