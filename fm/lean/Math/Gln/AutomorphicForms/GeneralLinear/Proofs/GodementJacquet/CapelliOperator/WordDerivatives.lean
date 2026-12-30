import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.IteratedOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CapelliWordDerivatives
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (smooth_smul_add dE_smul_add smooth_elemDeriv smooth_wordDeriv₂ wd_cons)
open GeneralLinearForms.GodementJacquet.RealDeterminantSmooth (fo fo_cons_eq_dE_add cap_eq)

variable {n : ℕ}

def P (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ) : Prop :=
  ∃ (s : Finset (List (Fin n × Fin n))) (c : List (Fin n × Fin n) → ℂ),
    ∀ F, IsSmoothOnRealGroup F → T F = ∑ w ∈ s, c w • wd w F

theorem smooth_zero_of_smooth {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := by
  have e : ((-1 : ℂ) • F + F) = 0 := by funext x; simp
  simpa [e] using smooth_smul_add hF hF (-1)

theorem elementaryDeriv_zero {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (a b : Fin n) :
    elementaryLieDerivative (MonoidHom.id _) a b (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have e : ((-1 : ℂ) • F + F) = 0 := by funext x; simp
  have h := dE_smul_add hF hF (-1) a b
  rw [e] at h
  rw [h]; funext x; simp

theorem smooth_sum_smul_wordDeriv {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (c : List (Fin n × Fin n) → ℂ)
    (s : Finset (List (Fin n × Fin n))) : IsSmoothOnRealGroup (∑ w ∈ s, c w • wd w F) := by
  induction s using Finset.induction_on with
  | empty => simpa using smooth_zero_of_smooth hF
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact smooth_smul_add (smooth_wordDeriv₂ hF a) ih (c a)

theorem elementaryDeriv_sum_smul_wordDeriv {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (c : List (Fin n × Fin n) → ℂ)
    (s : Finset (List (Fin n × Fin n))) (p : Fin n × Fin n) :
    elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (∑ w ∈ s, c w • wd w F) = ∑ w ∈ s, c w • wd (p :: w) F := by
  induction s using Finset.induction_on with
  | empty => simpa using elementaryDeriv_zero hF p.1 p.2
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dE_smul_add (smooth_wordDeriv₂ hF a) (smooth_sum_smul_wordDeriv hF c s), ih, wd_cons]

theorem P_congr {T T' : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (h : ∀ F, IsSmoothOnRealGroup F → T F = T' F)
    (h' : P T') : P T := by
  obtain ⟨s, c, hs⟩ := h'
  exact ⟨s, c, fun F hF => (h F hF).trans (hs F hF)⟩

theorem P_zero : P (n := n) fun _ => 0 := ⟨∅, fun _ => 0, fun F _ => by simp⟩

theorem P_id : P (n := n) fun F => F := ⟨{[]}, fun _ => 1, fun F _ => by simp; rfl⟩

theorem P_lin {T1 T2 : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (h1 : P T1) (h2 : P T2) (a : ℂ) :
    P fun F => a • T1 F + T2 F := by
  obtain ⟨s1, c1, e1⟩ := h1
  obtain ⟨s2, c2, e2⟩ := h2
  refine ⟨s1 ∪ s2, fun w => (if w ∈ s1 then a * c1 w else 0) + (if w ∈ s2 then c2 w else 0),
    fun F hF => ?_⟩
  beta_reduce
  rw [e1 F hF, e2 F hF]
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right, Finset.smul_sum]
  simp only [smul_smul]

theorem wordCombination_elementaryDeriv {T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (h : P T) (p : Fin n × Fin n) :
    P fun F => elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (T F) := by
  obtain ⟨s, c, e⟩ := h
  refine ⟨s.image (p :: ·), fun w => c w.tail, fun F hF => ?_⟩
  beta_reduce
  rw [e F hF, elementaryDeriv_sum_smul_wordDeriv hF, Finset.sum_image (fun x _ y _ hxy => List.cons_injective hxy)]
  rfl

theorem wordCombination_iteratedCapelliFactor (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) : P (fo σ u L) := by
  induction L with
  | nil => exact P_id
  | cons b L ih =>
    by_cases hb : σ b = b
    · refine P_congr (fun F _ => ?_) (P_lin ih (wordCombination_elementaryDeriv ih (σ b, b)) (u + ((n : ℂ) - 1) / 2 - b.val))
      funext x; rw [fo_cons_eq_dE_add]; simp only [hb, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · refine P_congr (fun F _ => ?_) (wordCombination_elementaryDeriv ih (σ b, b))
      funext x; rw [fo_cons_eq_dE_add]; simp only [hb, if_false, add_zero]

theorem P_sum {ι : Type} (t : Finset ι) (a : ι → ℂ) (T : ι → (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (h : ∀ i, P (T i)) : P fun F => ∑ i ∈ t, a i • T i F := by
  induction t using Finset.induction_on with
  | empty => simpa using P_zero (n := n)
  | insert i t hi ih =>
    refine P_congr (fun F _ => ?_) (P_lin (h i) ih (a i))
    rw [Finset.sum_insert hi]

theorem main : ConverseTheoremPreliminaries.St_r1 → CapelliAsIteratedDerivatives := by
  intro _ n u
  obtain ⟨s, c, e⟩ := P_sum Finset.univ (fun σ : Equiv.Perm (Fin n) => ((σ.sign : ℤ) : ℂ))
    (fun σ => fo σ u (List.finRange n)) (fun σ => wordCombination_iteratedCapelliFactor σ u _)
  refine ⟨s, c, fun F hF x => ?_⟩
  have h := congrFun (e F hF) x
  rw [cap_eq]
  simpa [Finset.sum_apply, smul_eq_mul] using h

end GeneralLinearForms.GodementJacquet.CapelliWordDerivatives
