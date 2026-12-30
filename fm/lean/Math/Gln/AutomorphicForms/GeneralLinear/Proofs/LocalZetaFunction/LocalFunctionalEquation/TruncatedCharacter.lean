import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem ioC {v : Pl k} {n : ℕ} {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin n) (v.adicCompletion k) →* H) (Ψ : Mx n (v.adicCompletion k) → ℂ) (Φ : H → ℂ) (a : ℂ) (e : ℤ) (g : H) :
    LocalMatrixIntegral μ j (restrictToDetValuation e fun y => a * Ψ y) Φ g = a * LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g := by
  unfold LocalMatrixIntegral
  rw [← integral_const_mul]
  congr 1; funext x
  unfold restrictToDetValuation
  split_ifs <;> ring

theorem tcS [AdeleTopologyProperties k] {v : Pl k} {n : ℕ} (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (ψ : G k n → ℂ) (a : ℤ → ℂ)
    (h : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ g = a e * ψ g) : tc v μ Ψ ψ = fun e => a e * TranslatedInnerProduct ψ ψ 1 := by
  funext e
  unfold tc TranslatedInnerProduct per
  rw [← integral_const_mul]
  congr 1; funext x
  simp only [h]; ring

theorem rationalRepresentation_mul_const {v : Pl k} {n : ℕ} {t : ℤ → ℂ} {P Q : ℂ[X]} (h : Rep v n t P Q) (a : ℂ) : Rep v n (fun e => t e * a) (Polynomial.C a * P) Q := by
  obtain ⟨hQ, σ, hs⟩ := h
  refine ⟨hQ, σ, fun s hσ => ?_⟩
  have := (hs s hσ).mul_left a
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have e1 : (fun e : ℤ => Q.eval (qs v s) * (qe v n s e * (t e * a))) = fun i => a * (Q.eval (qs v s) * (qe v n s i * t i)) := by
    funext e; ring
  rw [e1]; exact this

theorem rationalRepresentation_single (v : Pl k) (n : ℕ) (a : ℂ) : Rep v n (fun e => (if e = 0 then a else 0)) (Polynomial.C a) 1 := by
  refine ⟨one_ne_zero, 0, fun s _ => ?_⟩
  have : (fun e : ℤ => (1 : ℂ[X]).eval (qs v s) * (qe v n s e * (if e = 0 then a else 0))) = fun e => if e = 0 then a else 0 := by
    funext e
    by_cases he : e = 0
    · subst he; simp [qe]
    · simp [he]
  rw [this, Polynomial.eval_C]
  exact hasSum_ite_eq 0 a

theorem numerator_eq_zero_of_rationalRepresentation_zero {v : Pl k} (hq : 1 < q v) {n : ℕ} {P Q : ℂ[X]} (h : Rep v n (fun _ => 0) P Q) : P = 0 := by
  obtain ⟨_, σ, hs⟩ := h
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hz : ∀ s : ℂ, σ < s.re → P.eval (qs v s) = 0 := by
    intro s hσ
    have := hs s hσ
    simp only [mul_zero] at this
    exact this.unique hasSum_zero
  have hinj : Function.Injective fun m : ℕ => qs v ((σ + 1 + m : ℝ) : ℂ) := by
    intro a b hab
    have h1 : ‖qs v ((σ + 1 + a : ℝ) : ℂ)‖ = ‖qs v ((σ + 1 + b : ℝ) : ℂ)‖ := by
      have := congrArg norm hab; simpa using this
    unfold qs at h1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)] at h1
    simp only [Complex.neg_re, Complex.ofReal_re] at h1
    have := (Real.rpow_right_inj (by linarith : 0 < q v) (by linarith : q v ≠ 1)).1 h1
    have : (a : ℝ) = b := by linarith
    exact_mod_cast this
  refine Set.infinite_of_injective_forall_mem hinj fun m => ?_
  exact hz _ (by simp only [Complex.ofReal_re]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)

theorem ballChar_eq_indicatorChar (v : Pl k) (n : ℕ) (R : ℝ) : TruncatedTraceCharacter₂ v n R = TruncatedTraceCharacter (fun x : v.adicCompletion k => psi (ev v x)) {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R} := by
  funext x; simp [TruncatedTraceCharacter₂, TruncatedTraceCharacter]

end GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
