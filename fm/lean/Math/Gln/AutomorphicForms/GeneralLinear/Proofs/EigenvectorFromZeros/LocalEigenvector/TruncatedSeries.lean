import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.PolynomialOperators
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientSequences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators

section gen
variable {X Y : Type} (R : (X → ℂ) → (Y → ℂ) → Prop)

def Lin : Prop := ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ) (F : ι → X → ℂ) (F' : ι → Y → ℂ), (∀ i ∈ s, R (F i) (F' i)) →
  R (fun g => ∑ i ∈ s, c i * F i g) (fun g => ∑ i ∈ s, c i * F' i g)

variable {R}

theorem rel_iterate {e : (X → ℂ) → X → ℂ} {e' : (Y → ℂ) → Y → ℂ} (he : ∀ F F', R F F' → R (e F) (e' F')) (n : ℕ) :
    ∀ F F', R F F' → R (e^[n] F) (e'^[n] F') := by
  induction n with
  | zero => intro F F' h; exact h
  | succ n ih => intro F F' h; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact he _ _ (ih F F' h)

theorem rel_mvPolynomial_operator {m : ℕ} {e : Fin m → (X → ℂ) → X → ℂ} {e' : Fin m → (Y → ℂ) → Y → ℂ} (hl : Lin R)
    (he : ∀ i F F', R F F' → R (e i F) (e' i F')) (P : MvPolynomial (Fin m) ℂ) (F F') (h : R F F') :
    R (pe e P F) (pe e' P F') := by
  have fo : ∀ (n : Fin m → ℕ) (l : List (Fin m)),
      R (l.foldr (fun i G => (e i)^[n i] G) F) (l.foldr (fun i G => (e' i)^[n i] G) F') := by
    intro n l
    induction l with
    | nil => exact h
    | cons i l ih => exact rel_iterate (he i) _ _ _ ih
  exact hl _ P.support (fun n => P.coeff n) _ _ fun n _ => fo n _

theorem hp_rel {m : ℕ} {e : ℕ → (X → ℂ) → X → ℂ} {e' : ℕ → (Y → ℂ) → Y → ℂ} (hl : Lin R)
    (he : ∀ i, i < m → ∀ F F', R F F' → R (e (i + 1) F) (e' (i + 1) F')) (F F') (h : R F F') (j : ℕ) :
    R (hp e m j F) (hp e' m j F') := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => 
      have e1 : hp e m 0 F = F := by funext g; rw [hp]
      have e2 : hp e' m 0 F' = F' := by funext g; rw [hp]
      rw [e1, e2]; exact h
    | succ j =>
      have e1 : hp e m (j + 1) F = fun g => ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.val < m),
          (-1) ^ i.val * e (i.val + 1) (hp e m (j - i.val) F) g := by
        funext g; rw [hp, Finset.sum_filter]
      have e2 : hp e' m (j + 1) F' = fun g => ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.val < m),
          (-1) ^ i.val * e' (i.val + 1) (hp e' m (j - i.val) F') g := by
        funext g; rw [hp, Finset.sum_filter]
      rw [e1, e2]
      exact hl (Fin (j + 1)) _ (fun i => (-1) ^ i.val) _ _ fun i hi => he _ (Finset.mem_filter.1 hi).2 _ _ (ih _ (by omega))
end gen

section seq
variable {m : ℕ}

theorem lin_sc (w : ℂ) : Lin (fun s s' : (Fin m → ℤ) → ℂ => s' = fun l => w * s l) := by
  intro ι s c F F' h
  funext l
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]; ring

theorem Es_const_mul (w : ℂ) (i : ℕ) (s s' : (Fin m → ℤ) → ℂ) (h : s' = fun l => w * s l) : ElementaryShiftOnSequences i s' = fun l => w * ElementaryShiftOnSequences i s l := by
  funext l
  rw [h, ElementaryShiftOnSequences, ElementaryShiftOnSequences]
  split_ifs
  · rw [Finset.mul_sum]
  · rw [mul_zero]

theorem lin_tr (B : ℤ) : Lin (fun s s' : (Fin m → ℤ) → ℂ => ∀ l, ∑ i, l i ≤ B → s l = s' l) := by
  intro ι s c F F' h l hl
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi l hl]

theorem Es_congr_of_sum_le (B : ℤ) (i : ℕ) (s s' : (Fin m → ℤ) → ℂ) (h : ∀ l, ∑ i, l i ≤ B → s l = s' l) :
    ∀ l, ∑ i, l i ≤ B → ElementaryShiftOnSequences i s l = ElementaryShiftOnSequences i s' l := by
  intro l hl
  rw [ElementaryShiftOnSequences, ElementaryShiftOnSequences]
  split_ifs
  · refine Finset.sum_congr rfl fun I _ => h _ ?_
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hl
    split_ifs <;> omega
  · rfl

theorem truncated_series_eq_sal (hs : CompleteHomogeneousOnDeltaSequence) (α : ℂ) (J : ℕ) (l : Fin (m + 1) → ℤ) (hl : ∑ i, l i < J) :
    ∑ j ∈ Finset.range J, α ^ j * hp ElementaryShiftOnSequences (m + 1) j d0 l = firstCoordPowerSequence α l := by
  simp only [hs m]
  rw [firstCoordPowerSequence]
  by_cases h : ∀ i, i ≠ 0 → l i = 0
  · have hsum : ∑ i, l i = l 0 := Finset.sum_eq_single 0 (fun i _ hi => h i hi) (by simp)
    have h' : ∀ i : Fin (m + 1), i.val ≠ 0 → l i = 0 := fun i hi => h i fun e => hi (by rw [e]; rfl)
    by_cases h0 : 0 ≤ l 0
    · have hp0 : 0 ≤ l := fun i => by
        by_cases hi : i = 0
        · rw [hi]; exact h0
        · rw [h i hi]; rfl
      rw [if_pos ⟨hp0, h'⟩, hsum]
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
      rw [Finset.sum_eq_single a]
      · rw [if_pos ⟨ha, h⟩, mul_one, ha, zpow_natCast]
      · intro j _ hj
        rw [if_neg (fun e => hj (by have := e.1; omega)), mul_zero]
      · intro ha'
        exact absurd (Finset.mem_range.2 (by omega)) ha'
    · rw [if_neg (fun e => h0 (e.1 0))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (fun e => h0 (by rw [e.1]; positivity)), mul_zero]
  · rw [if_neg (fun e => h fun i hi => e.2 i fun e' => hi (Fin.ext e'))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun e => h e.2), mul_zero]
end seq

end GeneralLinearForms.Proofs₂.CoefficientSequences
