import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FirstRowVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

abbrev WordLetter (n : ℕ) : Type := Fin n × Fin n × Bool
abbrev FormalWordCombination (n : ℕ) : Type := List (ℂ × List (WordLetter n))

variable {n : ℕ}

def sc (c : ℂ) (a : FormalWordCombination n) : FormalWordCombination n := a.map fun x => (c * x.1, x.2)
def pre (p : WordLetter n) (a : FormalWordCombination n) : FormalWordCombination n := a.map fun x => (x.1, p :: x.2)
def cz (d : ℕ) (z : ℂ) (p : WordLetter n) : ℂ := if p.1 = p.2.1 ∧ p.2.2 = false then z * d else 0
def ex (d : ℕ) (z : ℂ) : List (WordLetter n) → FormalWordCombination n
  | [] => [(1, [])]
  | p :: w => pre p (ex d z w) ++ sc (cz d z p) (ex d z w)
def wordCombination₂ (d : ℕ) (z : ℂ) (S : Finset (List (WordLetter n))) (q : List (WordLetter n) → ℂ) : FormalWordCombination n := S.toList.flatMap fun w => sc (q w) (ex d z w)
def wordSupport (a : FormalWordCombination n) : Finset (List (WordLetter n)) := (a.map Prod.snd).toFinset
def cf (a : FormalWordCombination n) (w : List (WordLetter n)) : ℂ := (a.map fun x => if x.2 = w then x.1 else 0).sum

section ev
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] (f : List (WordLetter n) → Y)
def EvalFormalCombination (a : FormalWordCombination n) : Y := (a.map fun x => x.1 • f x.2).sum

theorem ev_cons (x : ℂ × List (WordLetter n)) (a : FormalWordCombination n) : EvalFormalCombination f (x :: a) = x.1 • f x.2 + EvalFormalCombination f a := by simp [EvalFormalCombination]
theorem ev_app (a b : FormalWordCombination n) : EvalFormalCombination f (a ++ b) = EvalFormalCombination f a + EvalFormalCombination f b := by simp [EvalFormalCombination]
theorem ev_sc (c : ℂ) (a : FormalWordCombination n) : EvalFormalCombination f (sc c a) = c • EvalFormalCombination f a := by
  induction a with
  | nil => simp [sc, EvalFormalCombination]
  | cons x a ih =>
    have : sc c (x :: a) = (c * x.1, x.2) :: sc c a := rfl
    rw [this, ev_cons, ev_cons, ih, smul_add, smul_smul]
theorem ev_pre (p : WordLetter n) (a : FormalWordCombination n) : EvalFormalCombination f (pre p a) = EvalFormalCombination (fun w => f (p :: w)) a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have : pre p (x :: a) = (x.1, p :: x.2) :: pre p a := rfl
    rw [this, ev_cons, ev_cons, ih]
theorem eval_wordCombination (d : ℕ) (z : ℂ) (S : Finset (List (WordLetter n))) (q : List (WordLetter n) → ℂ) : EvalFormalCombination f (wordCombination₂ d z S q) = ∑ w ∈ S, q w • EvalFormalCombination f (ex d z w) := by
  unfold wordCombination₂
  rw [← Finset.sum_map_toList]
  induction S.toList with
  | nil => rfl
  | cons w L ih => rw [List.flatMap_cons, ev_app, ev_sc, ih, List.map_cons, List.sum_cons]
theorem ev_fin (a : FormalWordCombination n) (S : Finset (List (WordLetter n))) (h : wordSupport a ⊆ S) : EvalFormalCombination f a = ∑ w ∈ S, cf a w • f w := by
  induction a with
  | nil => simp [EvalFormalCombination, cf]
  | cons x a ih =>
    have hx : x.2 ∈ S := h (by simp [wordSupport])
    have ha : wordSupport a ⊆ S := fun w hw => h (by simp only [wordSupport, List.map_cons, List.toFinset_cons]; exact Finset.mem_insert_of_mem hw)
    have e : ∀ w, cf (x :: a) w = (if x.2 = w then x.1 else 0) + cf a w := fun w => by simp [cf]
    simp only [e, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [ev_cons, ih ha, Finset.sum_ite_eq, if_pos hx]
end ev

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
