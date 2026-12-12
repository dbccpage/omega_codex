import Aleph.«1.1.0.0.96.LggrICountGap»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrINormalForms.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E5: retain all three published arithmetic iff statements and match Omega predicates. -/
namespace WitnessedDifference.LggrINormalForms
open LggrIMetricDefinitions LggrIMetricDefinitions.Source
open PaperAE004

namespace Source
theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :
    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pgd_iff_local_red_global_green (e1 e2 eg : Bool) :
    isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem zdr_iff_global_equals_local_product (e1 e2 eg : Bool) :
    isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_green_global_red_iff_ngd (e1 e2 eg : Bool) :
    localProduct e1 e2 = 1 ∧ b2i eg = 0 ↔ isNGD e1 e2 eg = true := by
  exact (ngd_iff_local_green_global_red e1 e2 eg).symm

theorem defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
      (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
      (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) := by
  exact
    ⟨ngd_iff_local_green_global_red e1 e2 eg,
      pgd_iff_local_red_global_green e1 e2 eg,
      zdr_iff_global_equals_local_product e1 e2 eg⟩


end Source
open Source

theorem E5_defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
    (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
    (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) :=
  defect_class_semantic_normal_forms e1 e2 eg


/-- Current Omega's Boolean definitions express the three semantic cases directly. -/
theorem omega_boolean_normal_forms (t : EvaluatorGluingDefect.EvalTriple) :
    (EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.loc t = true ∧ EvaluatorGluingDefect.gpass t = false) ∧
    (EvaluatorGluingDefect.pgd t = true ↔ EvaluatorGluingDefect.loc t = false ∧ EvaluatorGluingDefect.gpass t = true) ∧
    (EvaluatorGluingDefect.zdr t = true ↔ EvaluatorGluingDefect.gpass t = EvaluatorGluingDefect.loc t) := by
  refine ⟨?_,?_,?_⟩
  · simp only [EvaluatorGluingDefect.ngd,EvaluatorGluingDefect.gpass,Bool.and_eq_true,Bool.not_eq_true']
  · simp only [EvaluatorGluingDefect.pgd,EvaluatorGluingDefect.gpass,Bool.and_eq_true,Bool.not_eq_true']
  · change ((EvaluatorGluingDefect.loc t == t.eg) = true ↔ t.eg = EvaluatorGluingDefect.loc t)
    rw [beq_iff_eq]
    exact ⟨Eq.symm,Eq.symm⟩

/-- Arithmetic embeddings on the source right-hand sides agree with Omega verdicts. -/
theorem source_rhs_normal_forms (t : EvalTriple) :
    (localProduct t.e1 t.e2 = 1 ∧ b2i t.eg = 0 ↔
      EvaluatorGluingDefect.loc (toOmega t) = true ∧ EvaluatorGluingDefect.gpass (toOmega t) = false) ∧
    (localProduct t.e1 t.e2 = 0 ∧ b2i t.eg = 1 ↔
      EvaluatorGluingDefect.loc (toOmega t) = false ∧ EvaluatorGluingDefect.gpass (toOmega t) = true) ∧
    (b2i t.eg = localProduct t.e1 t.e2 ↔
      EvaluatorGluingDefect.gpass (toOmega t) = EvaluatorGluingDefect.loc (toOmega t)) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- A second derivation of the complete source E5 statement from current Omega. -/
theorem source_normal_forms_from_omega (t : EvalTriple) :
    (isNGD t.e1 t.e2 t.eg = true ↔ localProduct t.e1 t.e2 = 1 ∧ b2i t.eg = 0) ∧
    (isPGD t.e1 t.e2 t.eg = true ↔ localProduct t.e1 t.e2 = 0 ∧ b2i t.eg = 1) ∧
    (isZDR t.e1 t.e2 t.eg = true ↔ b2i t.eg = localProduct t.e1 t.e2) := by
  have h := omega_boolean_normal_forms (toOmega t)
  have r := source_rhs_normal_forms t
  refine ⟨?_,?_,?_⟩
  · change isNGDTriple t = true ↔ _
    rw [source_ngd t]
    exact h.1.trans r.1.symm
  · change isPGDTriple t = true ↔ _
    rw [source_pgd t]
    exact h.2.1.trans r.2.1.symm
  · change isZDRTriple t = true ↔ _
    rw [source_zdr t]
    exact h.2.2.trans r.2.2.symm

/-- Reuse current Omega's complete partition and its zero-defect equivalence. -/
theorem omega_signed_class_iffs (t : EvaluatorGluingDefect.EvalTriple) :
    (EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.delta t = -1) ∧
    (EvaluatorGluingDefect.pgd t = true ↔ EvaluatorGluingDefect.delta t = 1) ∧
    (EvaluatorGluingDefect.zdr t = true ↔ EvaluatorGluingDefect.delta t = 0) := by
  refine ⟨?_,?_,(EvaluatorGluingDefect.delta_eq_zero_iff_zdr t).symm⟩
  all_goals
    rcases EvaluatorGluingDefect.exactly_one_defect_class t with
      ⟨hn,hz,hp,hd⟩ | ⟨hn,hz,hp,hd⟩ | ⟨hn,hz,hp,hd⟩ <;> simp_all

theorem source_signed_class_iffs (t : EvalTriple) :
    (isNGD t.e1 t.e2 t.eg = true ↔ deltaEval t.e1 t.e2 t.eg = -1) ∧
    (isPGD t.e1 t.e2 t.eg = true ↔ deltaEval t.e1 t.e2 t.eg = 1) ∧
    (isZDR t.e1 t.e2 t.eg = true ↔ deltaEval t.e1 t.e2 t.eg = 0) := by
  change (isNGDTriple t = true ↔ deltaEval t.e1 t.e2 t.eg = -1) ∧
    (isPGDTriple t = true ↔ deltaEval t.e1 t.e2 t.eg = 1) ∧
    (isZDRTriple t = true ↔ deltaEval t.e1 t.e2 t.eg = 0)
  rw [source_ngd t,source_pgd t,source_zdr t,LggrICountGap.source_delta t]
  exact omega_signed_class_iffs (toOmega t)

end WitnessedDifference.LggrINormalForms
