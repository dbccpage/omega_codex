import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem bd_sum {I : Type*} (t : Finset I) (f : I → ℂ → ℕ) (h : ∀ i ∈ t, ∃ B : ℝ, ∀ s, f i s ≠ 0 → |s.re| ≤ B) :
    ∃ B : ℝ, ∀ s, ∑ i ∈ t, f i s ≠ 0 → |s.re| ≤ B := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun s e => (e (by simp)).elim⟩
  | insert a t ha ih =>
    obtain ⟨B₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨B₂, h₂⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    refine ⟨max B₁ B₂, fun s e => ?_⟩
    rw [Finset.sum_insert ha] at e
    by_cases z : f a s = 0
    · exact (h₂ s (by rwa [z, zero_add] at e)).trans (le_max_right _ _)
    · exact (h₁ s z).trans (le_max_left _ _)

theorem ord_prod {I : Type*} (t : Finset I) (F : I → ℂ → ℂ) (o : I → ℂ → ℤ) (m : ∀ i ∈ t, IsMeromorphicNowhereLocallyZero (F i))
    (e : ∀ i ∈ t, ∀ s, meromorphicOrderAt (F i) s = (o i s : ℤ)) (s : ℂ) :
    meromorphicOrderAt (fun s => ∏ i ∈ t, F i s) s = ((∑ i ∈ t, o i s : ℤ) : ℤ) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have := (isMeromorphicNowhereLocallyZero_const (c := 1) one_ne_zero).2 s
    rw [meromorphicOrderAt_const, if_neg one_ne_zero]; rfl
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [(m a (Finset.mem_insert_self _ _)).order_mul (IsMeromorphicNowhereLocallyZero.prod t fun i h => m i (Finset.mem_insert_of_mem h)),
      e a (Finset.mem_insert_self _ _), ih (fun i h => m i (Finset.mem_insert_of_mem h))
        (fun i h => e i (Finset.mem_insert_of_mem h))]
    rfl

variable {k : Fld} [NumberField k]

def ffP (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℕ := ∑ w ∈ ov p.le v, FF (supp (localComponentClass p.a.f w)) (supp (localComponentClass p.b.f w)) s

theorem meromorphicOrderAt_gamma_eq_count_sub (gl : Glob) (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) :
    IsMeromorphicNowhereLocallyZero (p.gam v 1) ∧ (∀ s, meromorphicOrderAt (p.gam v 1) s = (((ffP p v s : ℤ) - (ffP p v (s - 1) : ℤ) : ℤ) : ℤ)) ∧
    ∃ B : ℝ, ∀ s, ffP p v s ≠ 0 → |s.re| ≤ B := by
  have pa := fun w => SupportCharacterSeparation.pos gl p.a w
  have pb := fun w => SupportCharacterSeparation.pos gl p.b w
  have ca := fun w => allCuspidal_support (pa w).1
  have cb := fun w => allCuspidal_support (pb w).1
  have e : MeromorphicEq (p.gam v 1) fun s => ∏ w ∈ ov p.le v, multisetGammaFactor (supp (localComponentClass p.a.f w)) (supp (localComponentClass p.b.f w)) (ψv w) s := by
    refine MeromorphicEq.prod _ fun w _ => ?_
    rw [characterCompNorm_one, BaseChangeAndInduction.tw_one]
    exact gam_supp (pa w).2.2 (pa w).1 (pb w).1 (pa w).2.1 (pb w).2.1
  have m : ∀ w ∈ ov p.le v, IsMeromorphicNowhereLocallyZero (multisetGammaFactor (supp (localComponentClass p.a.f w)) (supp (localComponentClass p.b.f w)) (ψv w)) := fun w _ =>
    meromorphic_gamM_of_cuspidal (pa w).2.2 (ca w) (cb w)
  have d := fun w => divLoc _ (ψv w) _ _ (pa w).2.2 (ca w) (cb w)
  have M := IsMeromorphicNowhereLocallyZero.prod _ m
  refine ⟨M.congr e.symm, fun s => ?_, bd_sum _ _ fun w _ => (d w).2.1⟩
  rw [e.order s, ord_prod _ _ (fun w s => (FF (supp (localComponentClass p.a.f w)) (supp (localComponentClass p.b.f w)) s : ℤ) -
    (FF (supp (localComponentClass p.a.f w)) (supp (localComponentClass p.b.f w)) (s - 1) : ℤ)) m (fun w _ s => (d w).1 s) s]
  simp only [ffP, Finset.sum_sub_distrib, Nat.cast_sum]

theorem sum_count_eq_of_eulerFactor_eventually_eq (L : GammaComparisonOverExtensions) (gl : Glob) {I J : Type} [Fintype I] [Fintype J] (p : I → UnitaryCuspFormPair k) (q : J → UnitaryCuspFormPair k)
    (E : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) :
    ∑ i, ffP (p i) v s = ∑ j, ffP (q j) v s := by
  obtain ⟨c, c0, -, c2, -⟩ := L k I J p q E
  have e := c2 v 1 continuous_const
  have mp := IsMeromorphicNowhereLocallyZero.prod (Finset.univ : Finset I) fun i _ => (meromorphicOrderAt_gamma_eq_count_sub gl (p i) v).1
  have mq := IsMeromorphicNowhereLocallyZero.prod (Finset.univ : Finset J) fun j _ => (meromorphicOrderAt_gamma_eq_count_sub gl (q j) v).1
  refine congrFun (eq_of_sub_shift_eq_of_bounded_support (f := fun s => ∑ i, ffP (p i) v s) (g := fun s => ∑ j, ffP (q j) v s)
    (bd_sum _ _ fun i _ => (meromorphicOrderAt_gamma_eq_count_sub gl (p i) v).2.2) (bd_sum _ _ fun j _ => (meromorphicOrderAt_gamma_eq_count_sub gl (q j) v).2.2) fun s => ?_) s
  have o := e.order s
  rw [(isMeromorphicNowhereLocallyZero_const (c0 v)).order_mul mq, meromorphicOrderAt_const, if_neg (c0 v), zero_add,
    ord_prod _ _ (fun i s => (ffP (p i) v s : ℤ) - (ffP (p i) v (s - 1) : ℤ)) (fun i _ => (meromorphicOrderAt_gamma_eq_count_sub gl (p i) v).1)
      (fun i _ => (meromorphicOrderAt_gamma_eq_count_sub gl (p i) v).2.1),
    ord_prod _ _ (fun j s => (ffP (q j) v s : ℤ) - (ffP (q j) v (s - 1) : ℤ)) (fun j _ => (meromorphicOrderAt_gamma_eq_count_sub gl (q j) v).1)
      (fun j _ => (meromorphicOrderAt_gamma_eq_count_sub gl (q j) v).2.1)] at o
  have o' : ∑ i, ((ffP (p i) v s : ℤ) - (ffP (p i) v (s - 1) : ℤ)) = ∑ j, ((ffP (q j) v s : ℤ) - (ffP (q j) v (s - 1) : ℤ)) := by
    exact_mod_cast o
  simpa only [Finset.sum_sub_distrib, Nat.cast_sum] using o'

end TotallyRealFunctoriality.QuadraticStepLifting
