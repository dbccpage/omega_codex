import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace NewformFunctionalEquation
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem qe_eq_sqrt_pow_mul_zpow (hq : 1 < q v) (n : ℕ) (s : ℂ) (e : ℤ) : qe v n s e = ((√(q v) : ℂ) ^ (n + 1) * qs v s) ^ e := by
  have h0 : 0 < q v := by linarith
  have : (√(q v) : ℂ) = exp (Real.log (q v) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]; push_cast; congr 1; ring
  rw [LocalIntegralShift.qsE v h0, this, ← Complex.exp_nat_mul, ← Complex.exp_add, ← exp_int_mul, qe]
  congr 1; push_cast; ring

theorem laurent (hq : 1 < q v) {n : ℕ} {t : ℤ → ℂ} {P Q : ℂ[X]} (β : Multiset ℂ) (h : Rep v n t P Q) (a : ℤ → ℂ) (S : Finset ℤ)
    (ha : ∀ e, a e = ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * qe v n 0 (-(i : ℤ)) * t (e - i)) (hS : ∀ e ∉ S, a e = 0) (X : ℂ) (hX : X ≠ 0) :
    Q.eval X * ∑ e ∈ S, ((√(q v) : ℂ) ^ (n + 1) * X) ^ e * a e = eulerFactorPolynomial β X * P.eval X := by
  have h0 : 0 < q v := by linarith
  have hL : (Real.log (q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  have hc : (√(q v) : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 h0).ne')
  have hE := LocalIntegralShift.qsE v h0
  have d : Differentiable ℂ (qs v) := by rw [funext hE]; fun_prop
  have n0 : ∀ s, qs v s ≠ 0 := fun s => by rw [hE]; exact exp_ne_zero _
  obtain ⟨-, σ, hs⟩ := h
  have key := LocalFunctionalEquationCore.idt (f := fun s => Q.eval (qs v s) * ∑ e ∈ S, ((√(q v) : ℂ) ^ (n + 1) * qs v s) ^ e * a e)
    (g := fun s => (eulerPolynomial₃ β).eval (qs v s) * P.eval (qs v s))
    ((Q.differentiable.comp d).mul (Differentiable.fun_sum fun e _ => ((d.const_mul _).zpow (.inl fun s => mul_ne_zero hc (n0 s))).mul_const _))
    (((eulerPolynomial₃ β).differentiable.comp d).mul (P.differentiable.comp d)) (isOpen_lt continuous_const continuous_re : IsOpen {s : ℂ | σ < s.re})
    (z := ((σ + 1 : ℝ) : ℂ)) (by simp) fun s hσ => by
      have h1 := hasSum_sum (s := Finset.range (β.card + 1)) fun i _ => ((Equiv.subRight (i : ℤ)).hasSum_iff.2 (hs s hσ)).mul_left ((eulerPolynomial₃ β).coeff i * qs v s ^ i)
      rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (PoleOrderIdentity.natDegree_eulerPolynomial_le β))] at h1
      have h2 : HasSum (fun e => Q.eval (qs v s) * (((√(q v) : ℂ) ^ (n + 1) * qs v s) ^ e * a e)) _ :=
        (hasSum_sum_of_ne_finset_zero (s := S) fun e he => by rw [hS e he, mul_zero]).mul_left _
      refine h2.unique ?_
      convert h1 using 2 with e
      rw [ha, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := n0 s
      simp only [Function.comp, Equiv.subRight_apply, qe_eq_sqrt_pow_mul_zpow hq, hE 0, neg_zero, zero_mul, Complex.exp_zero, mul_one, zpow_sub₀ (mul_ne_zero hc this), _root_.zpow_neg, zpow_natCast, mul_pow]
      field_simp
  have hx : qs v (-log X / Real.log (q v)) = X := by rw [hE, neg_div, neg_neg, div_mul_cancel₀ _ hL, exp_log hX]
  have := congrFun key (-log X / Real.log (q v))
  rwa [hx, ← PoleOrdersEulerFactor.eul_eval] at this

theorem cancel {f g : ℂ → ℂ} (hf : ContinuousOn f {0}ᶜ) (hg : ContinuousOn g {0}ᶜ) {s : Set ℂ} (hs : s.Finite) (h : ∀ X ≠ 0, X ∉ s → f X = g X) : ∀ X ≠ 0, f X = g X :=
  fun _ hX => Set.EqOn.of_subset_closure (s := (insert 0 s)ᶜ) (fun X hX => h X (fun e => hX (.inl e)) fun e => hX (.inr e)) hf hg (fun _ hX e => hX (.inl e))
    (fun X _ => (hs.insert 0).countable.dense_compl ℝ X) hX

theorem refl_refl {Q : ℝ} (hQ : Q ≠ 0) (X : ℂ) : refl Q (refl Q X) = X := by
  have : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  simp [refl]; field_simp

theorem refl_ne {Q : ℝ} (hQ : Q ≠ 0) {X : ℂ} (hX : X ≠ 0) : refl Q X ≠ 0 := by simp [refl, hQ, hX]

variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem zetaOperator_mem_span_of_ops (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ} (hφ : F.V φ) (r : ℤ) : TA v L.μ L.β Ψ r φ ∈ spn {v} φ :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (O.lin Ψ hΨ Ψ hΨ φ φ _ 0 hφ hφ).1

theorem mem_space_of_mem_span (B : L.Base) {φ ψ} (hφ : F.V φ) (h : ψ ∈ spn {v} φ) : F.V ψ := ((B.local_span_stable φ hφ).2 ψ h).1

theorem Y_sum {Ψ φ} (S : Finset ℤ) (hS : ∀ e ∉ S, TA v L.μ L.β Ψ e φ = 0) (X : ℂ) :
    L.Y Ψ X φ = ∑ e ∈ S, ((√(q v) : ℂ) ^ (m + 2) * X) ^ e • TA v L.μ L.β Ψ e φ :=
  finsum_eq_sum_of_support_subset _ fun e he => by
    by_contra h
    exact he (by simp only [hS e h, smul_zero])

theorem exS (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ} (hφ : F.V φ) : ∃ S : Finset ℤ, ∀ e, e ∉ S ↔ TA v L.μ L.β Ψ e φ = 0 :=
  ⟨(eventually_cofinite.1 (O.fin Ψ hΨ φ hφ)).toFinset, fun e => by simp⟩

theorem Y_pi (B : L.Base) (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ φ'} (hφ : F.V φ) (hφ' : F.V φ') (S : Finset ℤ) (hS : ∀ e ∉ S, TA v L.μ L.β Ψ e φ = 0) (X : ℂ) :
    TranslatedInnerProduct (L.Y Ψ X φ) φ' 1 = ∑ e ∈ S, ((√(q v) : ℂ) ^ (m + 2) * X) ^ e * TranslatedInnerProduct (TA v L.μ L.β Ψ e φ) φ' 1 := by
  obtain ⟨b, hb⟩ := B.inner
  rw [← hb _ _ (mem_space_of_mem_span L B hφ (O.linY Ψ hΨ Ψ hΨ φ φ X 0 hφ hφ).1) hφ', Y_sum L S hS, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ => by rw [map_smul, LinearMap.smul_apply, hb _ _ (mem_space_of_mem_span L B hφ (zetaOperator_mem_span_of_ops L O hΨ hφ e)) hφ', smul_eq_mul]

theorem Y_rep (B : L.Base) (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ} (hφ : F.V φ) : ContinuousOn (fun X => TranslatedInnerProduct (L.Y Ψ X φ) φ 1) {0}ᶜ ∧
    ∀ P Q, Rep v (m + 1) (tc v L.μ Ψ φ) P Q → ∀ X ≠ 0, Q.eval X * TranslatedInnerProduct (L.Y Ψ X φ) φ 1 = eulerFactorPolynomial L.β X * P.eval X := by
  obtain ⟨S, hS⟩ := exS L O hΨ hφ
  obtain ⟨b, hb⟩ := B.inner
  have hc : (√(q v) : ℂ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (one_pos.trans B.q1)).ne')
  simp only [Y_pi L B O hΨ hφ hφ S fun e => (hS e).1]
  refine ⟨continuousOn_finsetSum _ fun e _ => (ContinuousOn.zpow₀ (by fun_prop) _ fun X hX => .inl (mul_ne_zero hc hX)).mul continuousOn_const,
    fun P Q h => laurent B.q1 L.β h _ S (fun e => ?_) fun e he => ?_⟩
  · rw [← hb _ _ (mem_space_of_mem_span L B hφ (zetaOperator_mem_span_of_ops L O hΨ hφ e)) hφ, TA, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact congrArg _ (hb _ _ (mem_space_of_mem_span L B hφ (O.lin Ψ hΨ Ψ hΨ φ φ _ 0 hφ hφ).1) hφ)
  · rw [(hS e).1 he, ← hb _ _ (.inl rfl) hφ, map_zero, LinearMap.zero_apply]

end NewformFunctionalEquation
end GeneralLinearForms.Newforms
