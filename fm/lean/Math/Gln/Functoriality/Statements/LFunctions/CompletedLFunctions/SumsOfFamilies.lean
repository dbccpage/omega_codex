import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaDecay
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.VerticalStripDecay
open SymmetricPowerDeduction.Loc (tenP)
open AdmissibleField.In (tenC)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (locR)
theorem bi {M N P : Type} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] (t : M → N → P)
    (h0 : ∀ b, t 0 b = 0) (h1 : ∀ a a' b, t (a + a') b = t a b + t a' b)
    (g0 : ∀ a, t a 0 = 0) (g1 : ∀ a b b', t a (b + b') = t a b + t a b')
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : ι → M) (B : ι' → N) :
    t (∑ i, A i) (∑ j, B j) = ∑ p : ι × ι', t (A p.1) (B p.2) := by
  have l : ∀ (S : Finset ι) b, t (∑ i ∈ S, A i) b = ∑ i ∈ S, t (A i) b := fun S b => by
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert a S ha ih => simp only [Finset.sum_insert ha, h1, ih]
  have r : ∀ (S : Finset ι') a, t a (∑ j ∈ S, B j) = ∑ j ∈ S, t a (B j) := fun S a => by
    induction S using Finset.induction_on with
    | empty => simp [g0]
    | insert a' S ha ih => simp only [Finset.sum_insert ha, g1, ih]
  rw [l, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => r _ _
theorem tenP_sum_sum {l : SymmetricPowerDeduction.Loc} {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : ι → l.Par) (B : ι' → l.Par) :
    tenP (∑ i, A i) (∑ j, B j) = ∑ p : ι × ι', tenP (A p.1) (B p.2) := by
  refine bi (M := l.Par) (N := l.Par) (P := l.Par) tenP (fun b => ?_) (fun a a' b => ?_) (fun a => ?_) (fun a b b' => ?_) A B
  · simp [tenP]
  · simp [tenP]
  · simp [tenP]
  · simp [tenP]
theorem tenC_sum_sum {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : ι → Multiset (ℤ × ℂ)) (B : ι' → Multiset (ℤ × ℂ)) :
    tenC (∑ i, A i) (∑ j, B j) = ∑ p : ι × ι', tenC (A p.1) (B p.2) := by
  refine bi tenC (fun b => ?_) (fun a a' b => ?_) (fun a => ?_) (fun a b b' => ?_) A B
  · simp [tenC]
  · simp [tenC]
  · simp [tenC]
  · simp [tenC]
end CompletedLFunctionTheory.VerticalStripDecay
namespace CompletedLFunctionTheory
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (locR)
theorem familySumProperties_holds : FamilySumProperties := by
  intro k _ ι _ φ
  refine ⟨fun T h => VerticalStripDecay.hasFunctionalEquationWithPoles_familyFinsetSum Finset.univ φ T h, fun ι' _ ψ => ?_⟩
  simp only [tenF, familySum]
  congr 1
  · funext v; exact VerticalStripDecay.tenP_sum_sum _ _
  · funext w; exact VerticalStripDecay.tenP_sum_sum (l := locR) _ _
  · funext w; exact VerticalStripDecay.tenC_sum_sum _ _
theorem isobaricSumPairReduction_holds : IsobaricSumPairReduction := by
  intro S D P A k _ r m ρ r' m' ρ' h h'
  have E := (A k (Fin r) fun i => AutomorphicRepComparison.famC (ρ i)).2 (Fin r') fun i => AutomorphicRepComparison.famC (ρ' i)
  have uniq : ∀ (p : Fin r × Fin r') t, RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t → ∀ t', RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t' → t = t' :=
    fun p t => ((D S k).2.2.1 (m p.1) (m' p.2) (ρ p.1) (ρ' p.2) t (h p.1).1).2
  let Tp : Fin r × Fin r' → Multiset ℝ := fun p =>
    if e : ∃ t, RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t then {e.choose} else 0
  refine ⟨∑ p, Tp p, ?_, fun t => ?_⟩
  · change HasFunctionalEquationWithPoles (tenF (familySum _) (familySum _)) _
    rw [E]
    refine (A k (Fin r × Fin r') _).1 Tp fun p => ?_
    have Q := P k (m p.1) (m' p.2) (ρ p.1) (ρ' p.2) (h p.1).1 (h' p.2).1 (h p.1).2 (h' p.2).2
    by_cases e : ∃ t, RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t
    · simp only [Tp, dif_pos e]; exact Q.2 _ e.choose_spec
    · simp only [Tp, dif_neg e]; exact Q.1 (not_exists.1 e)
  · have c : ∀ p, (Tp p).count t = if RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t then 1 else 0 := fun p => by
      by_cases e : ∃ t, RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t
      · simp only [Tp, dif_pos e, Multiset.count_singleton]
        by_cases d : RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t
        · rw [if_pos d, if_pos (uniq p t d _ e.choose_spec)]
        · rw [if_neg d, if_neg fun q : t = e.choose => d (by rw [q]; exact e.choose_spec)]
      · simp only [Tp, dif_neg e, Multiset.count_zero]
        rw [if_neg fun d => e ⟨t, d⟩]
    have hs : {p : Fin r × Fin r' | RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t} =
        ↑(Finset.univ.filter fun p : Fin r × Fin r' => RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t) := by
      ext p; simp
    rw [Multiset.count_sum', hs, Set.ncard_coe_finset, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ => c p
end CompletedLFunctionTheory
end
