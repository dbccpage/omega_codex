import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.Polarisation.RationalRepresentation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelPolarisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k]

def RationalFunctionalEquation (v : Pl k) (n : ℕ) (C : ℂ) (Pg Qg : ℂ[X]) (t t' : ℤ → ℂ) : Prop := ∃ P Q P' Q' : ℂ[X], Rep v n t P Q ∧ Rep v n t' P' Q' ∧
  ∀ X : ℂ, X ≠ 0 → C * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X))))

theorem RationalFunctionalEquation.comb {v : Pl k} {n : ℕ} {C : ℂ} {Pg Qg : ℂ[X]} {t₁ t₁' t₂ t₂' : ℤ → ℂ} (h₁ : RationalFunctionalEquation v n C Pg Qg t₁ t₁') (h₂ : RationalFunctionalEquation v n C Pg Qg t₂ t₂') (a b : ℂ) :
    RationalFunctionalEquation v n C Pg Qg (fun e => a * t₁ e + b * t₂ e) (fun e => conj a * t₁' e + conj b * t₂' e) := by
  obtain ⟨P₁, Q₁, P₁', Q₁', r₁, r₁', E₁⟩ := h₁
  obtain ⟨P₂, Q₂, P₂', Q₂', r₂, r₂', E₂⟩ := h₂
  refine ⟨_, _, _, _, repAdd r₁ r₂ a b, repAdd r₁' r₂' (conj a) (conj b), fun X hX => ?_⟩
  have e₁ := E₁ X hX
  have e₂ := E₂ X hX
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, map_add, map_mul, Complex.conj_conj]
  linear_combination (a * Q₂.eval X * conj (Q₂'.eval (conj (1 / (q v * X))))) * e₁ + (b * Q₁.eval X * conj (Q₁'.eval (conj (1 / (q v * X))))) * e₂

theorem rational_representation_cross_mul_eq {v : Pl k} (hq : 1 < q v) {n : ℕ} {t : ℤ → ℂ} {P₁ Q₁ P₂ Q₂ : ℂ[X]} (h₁ : Rep v n t P₁ Q₁) (h₂ : Rep v n t P₂ Q₂) : P₁ * Q₂ = P₂ * Q₁ := by
  have h := repAdd h₁ h₂ 1 (-1)
  have e : (fun e : ℤ => (1 : ℂ) * t e + -1 * t e) = fun _ => 0 := by funext e; ring
  rw [e] at h
  have := LocalFunctionalEquationCore.numerator_eq_zero_of_rationalRepresentation_zero hq h
  simp only [map_one, map_neg, one_mul, neg_mul] at this
  linear_combination this

theorem RationalFunctionalEquation.fin {v : Pl k} (hq : 1 < q v) {n : ℕ} {C K : ℂ} {Pg Qg : ℂ[X]} {T c : ℤ → ℂ} (h : RationalFunctionalEquation v n C Pg Qg T fun e => if e = 0 then K else 0)
    (hg : Rep v n c Pg Qg) (e₀ : ℤ) (hT : ∀ e < e₀, T e = 0) (hc : ∀ e < e₀, c e = 0) : ∀ e, C * T e = conj K * c e := by
  obtain ⟨P, Q, P', Q', r, r', E⟩ := h
  have hq0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q v ≠ 0)
  have hP' : P' = Polynomial.C K * Q' := by
    have := rational_representation_cross_mul_eq hq r' (LocalFunctionalEquationCore.rationalRepresentation_single v n K)
    rwa [mul_one] at this
  have hW : Polynomial.C C * P * Qg + Polynomial.C (-conj K) * Pg * Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : (({0} : Set ℂ) ∪ (fun y : ℂ => 1 / (q v * conj y)) '' {y | Q'.IsRoot y}).Finite :=
      (Set.finite_singleton _).union ((Polynomial.finite_setOf_isRoot r'.1).image _)
    refine hfin.infinite_compl.mono fun X hX => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_setOf_eq, not_or, not_exists, not_and] at hX
    obtain ⟨hX0, hX1⟩ := hX
    have hne : Q'.eval (conj (1 / (q v * X))) ≠ 0 := by
      intro h0
      refine hX1 _ h0 ?_
      simp only [Complex.conj_conj]
      field_simp
    have e := E X hX0
    rw [hP'] at e
    simp only [Polynomial.eval_mul, Polynomial.eval_C, map_mul] at e
    have hne' : conj (Q'.eval (conj (1 / (q v * X)))) ≠ 0 := by simpa using hne
    show Polynomial.IsRoot _ X
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    apply mul_right_cancel₀ hne'
    linear_combination e
  have h2 := repAdd r hg C (-conj K)
  rw [hW] at h2
  intro e
  have := repInj hq e₀ (fun e he => by show C * T e + -conj K * c e = 0; rw [hT e he, hc e he]; ring) h2 e
  have this : C * T e + -conj K * c e = 0 := this
  linear_combination this

end GeneralLinearForms.Proofs₂.LocalLevelPolarisation
