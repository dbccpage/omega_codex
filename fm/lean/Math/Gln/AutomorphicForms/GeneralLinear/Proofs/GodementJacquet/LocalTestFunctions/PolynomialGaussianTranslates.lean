import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.GaussianIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section gen
variable {X σ : Type}

theorem span_mul {T : Set (X → ℂ)} (hT : ∀ f ∈ T, ∀ g ∈ T, f * g ∈ T) {f g : X → ℂ} (hf : f ∈ Submodule.span ℂ T)
    (hg : g ∈ Submodule.span ℂ T) : f * g ∈ Submodule.span ℂ T := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hT a ha b hb

theorem poly_mem (S : Submodule ℂ (X → ℂ)) (h1 : (1 : X → ℂ) ∈ S) (hm : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) (φ : X → σ → ℂ)
    (hφ : ∀ r, (fun x => φ x r) ∈ S) (P : MvPolynomial σ ℂ) : (fun x => MvPolynomial.eval (φ x) P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : (fun x => MvPolynomial.eval (φ x) (MvPolynomial.C c)) = c • (1 : X → ℂ) := by
      funext x; simp
    rw [this]; exact S.smul_mem c h1
  | add P Q hP hQ =>
    have : (fun x => MvPolynomial.eval (φ x) (P + Q)) = (fun x => MvPolynomial.eval (φ x) P) + fun x => MvPolynomial.eval (φ x) Q := by
      funext x; simp
    rw [this]; exact S.add_mem hP hQ
  | mul_X P r hP =>
    have : (fun x => MvPolynomial.eval (φ x) (P * MvPolynomial.X r)) = (fun x => MvPolynomial.eval (φ x) P) * fun x => φ x r := by
      funext x; simp
    rw [this]; exact hm _ hP _ (hφ r)
end gen

section
variable {n : ℕ}

theorem mem_polynomialGaussianFunctions_iff (Ψ : Mx n ℝ → ℂ) : Ψ ∈ PolynomialGaussianFunctions n ↔ ∃ P, ∀ x, Ψ x = ev P x * (ga x : ℂ) := Iff.rfl

def LL (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] (Mx n ℝ → ℂ) where
  toFun P := fun x => ev P x * (ga x : ℂ)
  map_add' P Q := by funext x; simp only [ev_add, Pi.add_apply, add_mul]
  map_smul' c P := by
    funext x
    simp only [MvPolynomial.smul_eq_C_mul, ev_mul, ev_C, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

def T2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Mx n ℝ → ℂ) := {F | ∃ (u : Matrix (Fin n) (Fin n) ℝ → ℂ) (B : MvPolynomial (Fin n × Fin n) ℂ),
  F = fun z => u z.1 * ev B z.2}

theorem T2_mul : ∀ f ∈ T2 n, ∀ g ∈ T2 n, f * g ∈ T2 n := by
  rintro _ ⟨u, B, rfl⟩ _ ⟨u', B', rfl⟩
  refine ⟨u * u', B * B', ?_⟩
  funext z
  simp only [Pi.mul_apply, ev_mul]; ring

theorem T2_fin {F : Matrix (Fin n) (Fin n) ℝ × Mx n ℝ → ℂ} (hF : F ∈ Submodule.span ℂ (T2 n)) :
    ∃ W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ), FiniteDimensional ℂ W ∧ ∀ κ, ∃ B ∈ W, ∀ x, F (κ, x) = ev B x := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨u, B, rfl⟩ := hF
    refine ⟨Submodule.span ℂ {B}, inferInstance, fun κ => ⟨u κ • B, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self B), fun x => ?_⟩⟩
    rw [MvPolynomial.smul_eq_C_mul, ev_mul, ev_C]
  | zero => exact ⟨⊥, inferInstance, fun κ => ⟨0, zero_mem _, fun x => by rw [ev_zero]; rfl⟩⟩
  | add F G _ _ hF hG =>
    obtain ⟨W, hW, h⟩ := hF
    obtain ⟨W', hW', h'⟩ := hG
    refine ⟨W ⊔ W', inferInstance, fun κ => ?_⟩
    obtain ⟨B, hB, h⟩ := h κ
    obtain ⟨B', hB', h'⟩ := h' κ
    exact ⟨B + B', Submodule.add_mem_sup hB hB', fun x => by rw [ev_add, Pi.add_apply, h, h']⟩
  | smul c F _ hF =>
    obtain ⟨W, hW, h⟩ := hF
    refine ⟨W, hW, fun κ => ?_⟩
    obtain ⟨B, hB, h⟩ := h κ
    exact ⟨c • B, W.smul_mem c hB, fun x => by rw [MvPolynomial.smul_eq_C_mul, ev_mul, ev_C, Pi.smul_apply, h, smul_eq_mul]⟩

theorem lin_mem (P : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun z : Matrix (Fin n) (Fin n) ℝ × Mx n ℝ => ev P (of.symm (z.1 * of z.2))) ∈ Submodule.span ℂ (T2 n) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ × Mx n ℝ → ℂ) ∈ Submodule.span ℂ (T2 n) := by
    refine Submodule.subset_span ⟨fun _ => 1, 1, ?_⟩
    funext z; rw [ev_one, mul_one]; rfl
  have h2 : ∀ f ∈ Submodule.span ℂ (T2 n), ∀ g ∈ Submodule.span ℂ (T2 n), f * g ∈ Submodule.span ℂ (T2 n) :=
    fun f hf g hg => span_mul T2_mul hf hg
  unfold ev
  refine poly_mem (σ := Fin n × Fin n) (Submodule.span ℂ (T2 n)) h1 h2
    (fun z r => (((of.symm (z.1 * of z.2) : Mx n ℝ) r.1 r.2 : ℝ) : ℂ)) (fun r => ?_) P
  · have : (fun z : Matrix (Fin n) (Fin n) ℝ × Mx n ℝ => (((of.symm (z.1 * of z.2) : Mx n ℝ) r.1 r.2 : ℝ) : ℂ))
        = ∑ j, fun z : Matrix (Fin n) (Fin n) ℝ × Mx n ℝ => ((z.1 r.1 j : ℝ) : ℂ) * ev (MvPolynomial.X (j, r.2)) z.2 := by
      funext z
      simp [Matrix.mul_apply, ev_X]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨fun κ => ((κ r.1 j : ℝ) : ℂ), MvPolynomial.X (j, r.2), rfl⟩

theorem sq_tr (x : Mx n ℝ) : sq x = ((of x)ᵀ * of x).trace := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, of_apply, pow_two]
  exact Finset.sum_comm

theorem sq_orth {κ : GL (Fin n) ℝ} (h : transposeInverse₃ κ = κ) (x : Mx n ℝ) : sq (of.symm (κ.val * of x) : Mx n ℝ) = sq x := by
  have h1 : κ.valᵀ = κ.inv := by
    have := congrArg Units.inv h
    exact this
  rw [sq_tr, sq_tr, Equiv.apply_symm_apply, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ κ.val, h1, κ.inv_val,
    Matrix.one_mul]

theorem ga_orthogonal_mul_left {κ : GL (Fin n) ℝ} (h : transposeInverse₃ κ = κ) (x : Mx n ℝ) : ga (of.symm (κ.val * of x) : Mx n ℝ) = ga x := by
  rw [ga, ga, sq_orth h]

theorem dec_tr {Ψ : Mx n ℝ → ℂ} (h : Ψ ∈ PolynomialGaussianFunctions n) : (fun x => Ψ fun a b => x b a) ∈ PolynomialGaussianFunctions n := by
  obtain ⟨P, hP⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 h
  refine (mem_polynomialGaussianFunctions_iff _).2 ⟨MvPolynomial.rename Prod.swap P, fun x => ?_⟩
  rw [hP, ev, ev, MvPolynomial.eval_rename, ga, ga, sq, sq, Finset.sum_comm]
  rfl

theorem dec_lt {Ψ : Mx n ℝ → ℂ} (h : Ψ ∈ PolynomialGaussianFunctions n) : ∃ W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ), FiniteDimensional ℂ W ∧
    ∀ κ : GL (Fin n) ℝ, transposeInverse₃ κ = κ → ∃ B ∈ W, lt κ Ψ = LL n B := by
  obtain ⟨P, hP⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 h
  obtain ⟨W, hW, hB⟩ := T2_fin (lin_mem P)
  refine ⟨W, hW, fun κ hκ => ?_⟩
  obtain ⟨B, hBW, hB⟩ := hB κ.val
  refine ⟨B, hBW, ?_⟩
  funext x
  change Ψ (of.symm (κ.val * of x)) = ev B x * (ga x : ℂ)
  rw [hP, ga_orthogonal_mul_left hκ, hB]
end

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
