import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.LowerUnipotentFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl

theorem exF {m : ℕ} {f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (inv : ∀ (x : Blk (m + 1) 1 → v.adicCompletion k) g, f (uni x * g) = f g)
    (τ : v.adicCompletion k) (x : Mx m (v.adicCompletion k)) (u r : Fin m → v.adicCompletion k) :
    ex0 f (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x) = if h : τ ≠ 0 ∧ IsUnit (of x) then f (blockScalarDiagonal 1 (Units.mk0 τ h.1) * lo (Nat.add_comm 1 m) h.2.unit * Lw u) else 0 := by
  unfold ex0
  by_cases h : τ ≠ 0 ∧ IsUnit (of x)
  · have hu : IsUnit (of (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_blockMatrix₃]; exact (IsUnit.mk0 τ h.1).mul ((Matrix.isUnit_iff_isUnit_det _).1 h.2))
    rw [dif_pos hu, dif_pos h]
    obtain ⟨y, hy⟩ := fac (Units.mk0 τ h.1) r u h.2.unit
    have e : hu.unit = uni y * (blockScalarDiagonal 1 (Units.mk0 τ h.1) * lo (Nat.add_comm 1 m) h.2.unit * Lw u) := by
      apply Units.ext
      rw [← hy, IsUnit.unit_spec, IsUnit.unit_spec]; rfl
    rw [e, inv]
  · rw [dif_neg h, dif_neg]
    intro hu
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [det_blockMatrix₃] at this
    exact h ⟨(isUnit_iff_ne_zero.1 (isUnit_of_mul_isUnit_left this)), (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)⟩

theorem norm_bk_le_iff {m : ℕ} {R : ℝ} (R0 : 0 ≤ R) (a : v.adicCompletion k) (r w : Fin m → v.adicCompletion k) (x : Mx m (v.adicCompletion k)) :
    ‖bk a r w x‖ ≤ R ↔ (‖a‖ ≤ R ∧ ‖r‖ ≤ R) ∧ ‖w‖ ≤ R ∧ ‖x‖ ≤ R := by
  simp only [pi_norm_le_iff_of_nonneg R0, Fin.forall_fin_succ, borderedMatrix_zero_zero, borderedMatrix_zero_succ, borderedMatrix_succ_zero, borderedMatrix_succ_succ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => (h2 i).1, fun i => (h2 i).2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun i => ⟨h2 i, h3 i⟩⟩

theorem Lw_mem_Kl_of_norm_le (hb : St_bas) {m : ℕ} {t : v.adicCompletion k} (t1 : ‖t‖ ≤ 1) {u : Fin m → v.adicCompletion k} (hu : ∀ j, ‖u j‖ ≤ ‖t‖) : Lw u ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t := by
  have key : ∀ w : Fin m → v.adicCompletion k, (∀ j, ‖w j‖ ≤ ‖t‖) → ∀ a b, ‖(of (bk (1 : v.adicCompletion k) 0 w (of.symm 1)) - 1) a b‖ ≤ ‖t‖ := by
    intro w hw a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, hw]
  exact kl_of (hb k) t _ ‖t‖ t1 le_rfl (key u hu) (key (-u) fun j => by simpa using hu j)

def AA (v : Pl k) (m : ℕ) (R : ℝ) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (e : ℤ) (τ : v.adicCompletion k) (x : Mx m (v.adicCompletion k)) (u : Fin m → v.adicCompletion k) : ℂ :=
  (‖(of x).det‖ : ℂ) * (if Valued.v (τ * (of x).det) = WithZero.exp (-e) then 1 else 0) * (if ‖of x *ᵥ u‖ ≤ R ∧ ‖x‖ ≤ R then psi (ev v τ) * psi (ev v (of x).trace) else 0) *
    (if h : τ ≠ 0 ∧ IsUnit (of x) then f (blockScalarDiagonal 1 (Units.mk0 τ h.1) * lo (Nat.add_comm 1 m) h.2.unit * Lw u) else 0)

theorem pw {m : ℕ} {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (inv : ∀ (x : Blk (m + 1) 1 → v.adicCompletion k) g, f (uni x * g) = f g)
    {R : ℝ} (R0 : 0 ≤ R) (e : ℤ) (τ : v.adicCompletion k) (x : Mx m (v.adicCompletion k)) (u r : Fin m → v.adicCompletion k) :
    (‖(of x).det‖ : ℂ) * (ex0 f (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x) * restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R) (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x)) =
      AA v m R f e τ x u * (if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then psi (ev v (r ⬝ᵥ u)) else 0) := by
  rw [exF inv]
  unfold restrictToDetValuation TruncatedTraceCharacter₂ AA
  rw [det_blockMatrix₃, trace_blockMatrix₂]
  simp only [norm_bk_le_iff R0]
  have a1 : psi (ev v (τ + r ⬝ᵥ u + (of x).trace)) = psi (ev v τ) * psi (ev v (r ⬝ᵥ u)) * psi (ev v (of x).trace) := by
    rw [hχ.add, hχ.add]
  rw [a1]
  by_cases c1 : Valued.v (τ * (of x).det) = WithZero.exp (-e) <;> by_cases c2 : ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R <;> by_cases c3 : ‖of x *ᵥ u‖ ≤ R ∧ ‖x‖ ≤ R <;> simp only [c1, c2, c3, if_true, if_false, and_self, and_true, and_false, true_and, false_and] <;> ring

end GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
