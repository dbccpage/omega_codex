import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.Integrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {hl : 0 < l} {hn : l ≤ n} {F : (Fin l → ℝ) → ℂ} {Ψ : GL (Fin n) ℝ → ℂ}

theorem col_smul_val (c : ℝ) (w : Fin l → ℝ) :
    (col l (c • w) : GL (Fin n) ℝ).val = 1 + c • ((col l w : GL (Fin n) ℝ).val - 1) := by
  ext i j
  rw [col_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, col_entry, one_apply]
  split_ifs <;> simp

theorem col_sub_one (w : Fin l → ℝ) (i j : Fin n) :
    ((col l w : GL (Fin n) ℝ).val - 1) i j = if e : i.val < l ∧ j.val = l then w ⟨i, e.1⟩ else 0 := by
  rw [Matrix.sub_apply, col_entry, one_apply, add_sub_cancel_left]

theorem dpt (hm : St_mat) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (ξ x : Fin l → ℝ) (b : Fin l) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Ψ (col l (x + u • Pi.single b 1) * (gc n hl hn ξ)⁻¹))
      (∑ c : Fin l, ((rwM l l (cl hl ξ) c b : ℝ) : ℂ) *
        wd [(Fin.castLE hn c, ⟨l, hln⟩)] Ψ (col l (x + s • Pi.single b 1) * (gc n hl hn ξ)⁻¹)) s := by
  set A := ga hl (cl hl ξ) (cl_pos hl ξ) with hA
  have hG : gc n hl hn ξ = up hn A := rfl
  set G := gc n hl hn ξ
  set w : Fin l → ℝ := A.val *ᵥ Pi.single b 1 with hw
  set z : ℝ → GL (Fin n) ℝ := fun u => col l (x + u • Pi.single b 1) * G⁻¹ with hz
  set N : Matrix (Fin n) (Fin n) ℝ := (col l w : GL (Fin n) ℝ).val - 1 with hN
  have hcj : ∀ v : Fin l → ℝ, (col l v : GL (Fin n) ℝ) * G⁻¹ = G⁻¹ * col l (A.val *ᵥ v) := fun v => by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hG, ((hm ℝ n).cj l hn A v).1, mul_assoc, mul_inv_cancel, mul_one]
  have h1 : ∀ u, z u = z s * col l ((u - s) • w) := fun u => by
    have e : x + u • Pi.single b (1 : ℝ) = (x + s • Pi.single b 1) + (u - s) • Pi.single b 1 := by
      rw [sub_smul]; abel
    simp only [hz]
    rw [e, ((hm ℝ n).col l _ _).2.1, mul_assoc, hcj, mulVec_smul, ← mul_assoc]
  have h2 : ∀ u, (z u).val = (z s).val + (u - s) • ((z s).val * N) := fun u => by
    rw [h1 u, Units.val_mul, col_smul_val, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have h3 := (hr n Ψ hΨ).2.2.2.2 z ((z s).val * N) s (Eventually.of_forall h2)
  have h4 : (z s).inv * ((z s).val * N) = N := by rw [← Matrix.mul_assoc, (z s).inv_val, Matrix.one_mul]
  rw [h4] at h3
  convert h3 using 1
  rw [GeneralLinearForms.Proofs₂.MatrixBlockEmbedding.sum_castLE hn]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (⟨l, hln⟩ : Fin n)]
    · rw [hN, col_sub_one, dif_pos ⟨c.2, rfl⟩, hw, mulVec_single_one]
      rfl
    · intro d _ hd
      rw [hN, col_sub_one, dif_neg (fun e => hd (Fin.ext e.2))]; simp
    · simp
  · intro i hi
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [hN, col_sub_one, dif_neg (fun e => absurd e.1 (not_lt.2 hi))]; simp

theorem hasDerivAt_fourier_exp (ξ y : Fin l → ℝ) (b : Fin l) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-(2 * Real.pi * I * ((ξ ⬝ᵥ (y + u • Pi.single b 1) : ℝ) : ℂ))))
      (exp (-(2 * Real.pi * I * ((ξ ⬝ᵥ (y + s • Pi.single b 1) : ℝ) : ℂ))) * -(2 * Real.pi * I * ((ξ b : ℝ) : ℂ))) s := by
  have h0 : HasDerivAt (fun u : ℝ => ((ξ ⬝ᵥ (y + u • Pi.single b 1) : ℝ) : ℂ)) ((ξ b : ℝ) : ℂ) s := by
    have e : (fun u : ℝ => ξ ⬝ᵥ (y + u • Pi.single b 1)) = fun u => ξ ⬝ᵥ y + u * ξ b := by
      funext u
      rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    have h : HasDerivAt (fun u : ℝ => ξ ⬝ᵥ (y + u • Pi.single b 1)) (ξ b) s := by
      rw [e]
      simpa using ((hasDerivAt_id s).mul_const (ξ b)).const_add (ξ ⬝ᵥ y)
    exact h.ofReal_comp
  exact ((h0.const_mul (2 * Real.pi * I)).neg).cexp

def F1 (F : (Fin l → ℝ) → ℂ) (b : Fin l) : (Fin l → ℝ) → ℂ := fun ξ => (-(2 * Real.pi * I * ((ξ b : ℝ) : ℂ))) * F ξ
def RowEntryMultiple (F : (Fin l → ℝ) → ℂ) (c b : Fin l) : (Fin l → ℝ) → ℂ := fun ξ => ((rwM l l ξ c b : ℝ) : ℂ) * F ξ

theorem hasDerivAt_oscillatoryIntegrand (hm : St_mat) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (ξ x y : Fin l → ℝ) (b : Fin l) (s : ℝ) :
    HasDerivAt (fun u : ℝ => tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ)
      (tg n hl hn (F1 F b) Ψ (x + s • Pi.single b 1) (y + s • Pi.single b 1) ξ +
        ∑ c : Fin l, tg n hl hn (RowEntryMultiple F c b) (wd [(Fin.castLE hn c, ⟨l, hln⟩)] Ψ)
          (x + s • Pi.single b 1) (y + s • Pi.single b 1) ξ) s := by
  by_cases h : F ξ = 0
  · have e1 : (fun u : ℝ => tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ) = fun _ => 0 :=
      funext fun u => tg_eq_zero_of_eq_zero h _ _
    rw [e1, tg_eq_zero_of_eq_zero (by simp [F1, h]), Finset.sum_eq_zero fun c _ => tg_eq_zero_of_eq_zero (by simp [RowEntryMultiple, h]) _ _, add_zero]
    exact hasDerivAt_const _ _
  · have h1 := ((hasDerivAt_fourier_exp ξ y b s).const_mul (F ξ)).mul (dpt (hl := hl) (hn := hn) hm hr hΨ hln ξ x b s)
    rw [cl_eq hl hF h] at h1
    refine (show HasDerivAt (fun u : ℝ => tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ) _ s from h1).congr_deriv ?_
    simp only [tg, F1, RowEntryMultiple]
    rw [Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
