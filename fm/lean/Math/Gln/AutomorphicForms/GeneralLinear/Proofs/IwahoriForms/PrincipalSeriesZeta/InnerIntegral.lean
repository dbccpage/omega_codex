import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.IntegrandMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem ph_eq_of_diagonal (χ : v.adicCompletion k → ℂ) (α : List ℂ) (R : ℝ) (s : ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (p : Tri n) (h : p.1.1 = p.1.2) :
    ph χ α R s κ p = fun x => if ‖x‖ ≤ R then χ (x * κ.val p.1.2 p.1.1) * IwahoriForms.dE v (α.getD p.1.1.val 1) s x else 0 := by
  funext x; simp only [ph, if_pos h]

theorem ph_eq_of_off_diagonal (χ : v.adicCompletion k → ℂ) (α : List ℂ) (R : ℝ) (s : ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (p : Tri n) (h : p.1.1 ≠ p.1.2) :
    ph χ α R s κ p = fun x => if ‖x‖ ≤ R then χ (x * κ.val p.1.2 p.1.1) else 0 := by
  funext x; simp only [ph, if_neg h, mul_one]

theorem norm_entryIntegrand_eq_norm_one {χ : v.adicCompletion k → ℂ} (h1 : ∀ x, ‖χ x‖ = 1) (α : List ℂ) (R : ℝ) (s : ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (p : Tri n) (x : v.adicCompletion k) :
    ‖ph χ α R s κ p x‖ = ‖ph χ α R s 1 p x‖ := by
  simp only [ph]
  split_ifs <;> simp [h1]

variable (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] [ProperSpace (v.adicCompletion k)]

structure Dat (χ : v.adicCompletion k → ℂ) (α : List ℂ) (R : ℝ) (s : ℂ) (a : ℕ → ℂ) (V : ℂ) : Prop where
  iD : ∀ (i : ℕ) u, Integrable (fun x => if ‖x‖ ≤ R then χ (x * u) * IwahoriForms.dE v (α.getD i 1) s x else 0) μ
  vD : ∀ (i : ℕ) u, ‖u‖ = 1 → ∫ x, (if ‖x‖ ≤ R then χ (x * u) * IwahoriForms.dE v (α.getD i 1) s x else 0) ∂μ = a i
  iO : ∀ u, Integrable (fun x => if ‖x‖ ≤ R then χ (x * u) else 0) μ
  vO : ∀ u, ∫ x, (if ‖x‖ ≤ R then χ (x * u) else 0) ∂μ = if ∀ x, ‖x‖ ≤ R → χ (x * u) = 1 then V else 0

variable {μ} {χ : v.adicCompletion k → ℂ} {α : List ℂ} {R : ℝ} {s : ℂ} {a : ℕ → ℂ} {V : ℂ}

theorem integrable_entryIntegrand (D : Dat μ χ α R s a V) (κ : GL (Fin n) (v.adicCompletion k)) (p : Tri n) : Integrable (ph χ α R s κ p) μ := by
  by_cases h : p.1.1 = p.1.2
  · rw [ph_eq_of_diagonal _ _ _ _ _ _ h]; exact D.iD _ _
  · rw [ph_eq_of_off_diagonal _ _ _ _ _ _ h]; exact D.iO _

theorem in_int (D : Dat μ χ α R s a V) (κ : GL (Fin n) (v.adicCompletion k)) : Integrable (fun b : Tri n → v.adicCompletion k => ∏ p, ph χ α R s κ p (b p)) (Measure.pi fun _ => μ) :=
  Integrable.fintype_prod fun p => integrable_entryIntegrand D κ p

def SR (χ : v.adicCompletion k → ℂ) (R : ℝ) (n : ℕ) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | ∀ p : Tri n, p.1.1 ≠ p.1.2 → ∀ x, ‖x‖ ≤ R → χ (x * κ.val p.1.2 p.1.1) = 1}

theorem in_val (D : Dat μ χ α R s a V) (κ : GL (Fin n) (v.adicCompletion k)) (hu : κ ∈ SR χ R n → ∀ i, ‖κ.val i i‖ = 1) :
    ∫ b : Tri n → v.adicCompletion k, ∏ p, ph χ α R s κ p (b p) ∂(Measure.pi fun _ => μ) = if κ ∈ SR χ R n then (∏ i : Fin n, a i.val) * ∏ p : Tri n, (if p.1.1 = p.1.2 then 1 else V) else 0 := by
  rw [integral_fintype_prod_eq_prod (f := fun p => ph χ α R s κ p)]
  split_ifs with h
  · have e0 : ∏ i : Fin n, a i.val = ∏ p : Tri n, (if p.1.1 = p.1.2 then a p.1.1.val else 1) := (prod_diag (fun p : Tri n => a p.1.1.val)).symm
    rw [e0, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases e : p.1.1 = p.1.2
    · rw [ph_eq_of_diagonal _ _ _ _ _ _ e, if_pos e, if_pos e, mul_one]
      refine D.vD _ _ ?_
      rw [← e]; exact hu h _
    · rw [ph_eq_of_off_diagonal _ _ _ _ _ _ e, if_neg e, if_neg e, one_mul, D.vO, if_pos (h p e)]
  · have : ∃ p : Tri n, p.1.1 ≠ p.1.2 ∧ ¬ ∀ x, ‖x‖ ≤ R → χ (x * κ.val p.1.2 p.1.1) = 1 := by
      by_contra hc; push Not at hc; exact h fun p hp => hc p hp
    obtain ⟨p, e, hp⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [ph_eq_of_off_diagonal _ _ _ _ _ _ e, D.vO, if_neg hp]

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
