import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.StoneWeierstrass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

def sv (e : Fin n → Bool) : Fin n → ℝˣ := fun i => if e i then -1 else 1
def chi (ε : ℕ → ℕ) (e : Fin n → Bool) : ℂ := ∏ i : Fin n, (((sv e i : ℝˣ) : ℝ) : ℂ) ^ ε i
def sub (e : Fin n → Bool) (P : Pol n) : Pol n :=
  MvPolynomial.bind₁ (fun p : Fin n × Fin n => MvPolynomial.C ((((sv e p.1 : ℝˣ) : ℝ)) : ℂ) * MvPolynomial.X p) P
def avg (ε : ℕ → ℕ) (P : Pol n) : Pol n :=
  ∑ e : Fin n → Bool, MvPolynomial.C (((2 : ℂ) ^ n)⁻¹ * (chi ε e)⁻¹) * sub e P

theorem evalMatrix_add (P Q : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (P + Q) x = evM P x + evM Q x := by
  simp [evM]
theorem evalMatrix_mul (P Q : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (P * Q) x = evM P x * evM Q x := by
  simp [evM]
theorem evalMatrix_C (a : ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : evM (MvPolynomial.C a : Pol n) x = a := by
  simp [evM]
theorem evalMatrix_sum (s : Finset (Fin n → Bool)) (P : (Fin n → Bool) → Pol n) (x : Matrix (Fin n) (Fin n) ℝ) :
    evM (∑ e ∈ s, P e) x = ∑ e ∈ s, evM (P e) x := by
  simp [evM, map_sum]

theorem bind_ev (F : Fin n × Fin n → Pol n) (P : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) :
    evM (MvPolynomial.bind₁ F P) x = MvPolynomial.eval (fun p => evM (F p) x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evM]
  | add p q hp hq => simp only [map_add, evalMatrix_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, evalMatrix_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]

theorem dg_mul_val_apply (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ) (a b : Fin n) :
    (dg t * o).val a b = (t a : ℝ) * o.val a b := by
  rw [Units.val_mul]
  show (diagonal (fun i => ((t i : ℝˣ) : ℝ)) * o.val) a b = _
  rw [Matrix.diagonal_mul]

theorem sub_ev (e : Fin n → Bool) (P : Pol n) (o : GL (Fin n) ℝ) :
    evM (sub e P) o.val = evM P (dg (sv e) * o).val := by
  rw [sub, bind_ev]
  simp only [evalMatrix_mul, evalMatrix_C]
  unfold evM
  refine congrArg (fun F => MvPolynomial.eval F P) (funext fun p => ?_)
  simp only [MvPolynomial.eval_X]
  rw [dg_mul_val_apply]; push_cast; ring

theorem sv_xor_eq_mul (e f : Fin n → Bool) (i : Fin n) : sv (fun j => xor (e j) (f j)) i = sv e i * sv f i := by
  unfold sv; cases h1 : e i <;> cases h2 : f i <;> simp [h1, h2]

theorem coe_sv_eq_ite (e : Fin n → Bool) (i : Fin n) : ((sv e i : ℝˣ) : ℝ) = if e i then -1 else 1 := by
  unfold sv; split_ifs <;> simp

theorem norm_sv_eq_one (e : Fin n → Bool) (i : Fin n) : ‖((sv e i : ℝˣ) : ℝ)‖ = 1 := by
  rw [coe_sv_eq_ite]; split_ifs <;> simp

theorem chi_xor (ε : ℕ → ℕ) (e f : Fin n → Bool) : chi ε (fun j => xor (e j) (f j)) = chi ε e * chi ε f := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [sv_xor_eq_mul, Units.val_mul]; push_cast; rw [mul_pow]

theorem chi_norm (ε : ℕ → ℕ) (e : Fin n → Bool) : ‖chi ε e‖ = 1 := by
  unfold chi
  rw [norm_prod]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rw [norm_pow, Complex.norm_real, norm_sv_eq_one, one_pow]

theorem chi_ne (ε : ℕ → ℕ) (e : Fin n → Bool) : chi ε e ≠ 0 := by
  intro h; have := chi_norm ε e; rw [h, norm_zero] at this; exact zero_ne_one this

theorem chi_sq (ε : ℕ → ℕ) (f : Fin n → Bool) : chi ε f * chi ε f = 1 := by
  rw [← chi_xor]
  have : (fun j => xor (f j) (f j)) = fun _ => false := by funext j; simp
  rw [this]; unfold chi; refine Finset.prod_eq_one (fun i _ => ?_); simp [sv]

theorem of_sign (t : Fin n → ℝˣ) (ht : ∀ i, ‖(t i : ℝ)‖ = 1) : ∃ f : Fin n → Bool, sv f = t := by
  refine ⟨fun i => decide ((t i : ℝ) < 0), funext fun i => Units.ext ?_⟩
  rw [coe_sv_eq_ite]
  have h := ht i
  rw [Real.norm_eq_abs] at h
  rcases (abs_eq zero_le_one).mp h with h1 | h1
  · rw [h1]; simp
  · rw [h1]; simp

theorem diagonalUnit_mul_eq_pointwise (t s : Fin n → ℝˣ) : dg t * dg s = dg (fun i => t i * s i) := by
  apply Units.ext
  rw [Units.val_mul]
  show diagonal (fun i => ((t i : ℝˣ) : ℝ)) * diagonal (fun i => ((s i : ℝˣ) : ℝ)) =
    diagonal (fun i => ((t i * s i : ℝˣ) : ℝ))
  rw [diagonal_mul_diagonal]; simp

theorem evalMatrix_signAverage (ε : ℕ → ℕ) (P : Pol n) (o : GL (Fin n) ℝ) :
    evM (avg ε P) o.val = ∑ e : Fin n → Bool, ((2 : ℂ) ^ n)⁻¹ * (chi ε e)⁻¹ * evM P (dg (sv e) * o).val := by
  rw [avg, evalMatrix_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [evalMatrix_mul, evalMatrix_C, sub_ev]

end
end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
