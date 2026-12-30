import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods)
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal elementaryLieDerivative cj capelli)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc finiteVectorTensor globalInducedModule)
open IsobaricSumTheory (adelicUnipotent ForallNumberFieldRank ForallNumberFieldBlockSizes)
open ScalarSubquotient (IsIrreducibleSubquotient Isom Line Comm Pres ActsLocallyFinitely Ops)
namespace ConstantTermDescent
theorem sumCast {r : ℕ} (m : Fin r → ℕ) (x : ℕ) (i : Fin r) :
    ∑ l with l < i.castSucc, (Fin.snoc m x : Fin (r + 1) → ℕ) l = ∑ l with l < i, m l := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc]
  rw [if_neg (not_lt.2 (Fin.le_last _)), add_zero]
theorem sumLast {r : ℕ} (m : Fin r → ℕ) (x : ℕ) :
    ∑ l with l < Fin.last r, (Fin.snoc m x : Fin (r + 1) → ℕ) l = ∑ l, m l := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_last, if_true, Fin.snoc_castSucc, lt_self_iff_false, if_false, add_zero]
theorem cutsEx (c : Finset ℕ) (n : ℕ) : ∃ (r : ℕ) (m : Fin r → ℕ), n = ∑ i, m i ∧ (∀ i, 0 < m i) ∧
    ∀ j, 0 < j → j < n → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Fin.elim0, by simp, fun i => i.elim0, fun j a b => by omega⟩
  obtain ⟨t, tS, ub⟩ : ∃ t ∈ insert 0 (c.filter (· < n)), ∀ x ∈ insert 0 (c.filter (· < n)), x ≤ t :=
    ⟨_, Finset.max'_mem _ ⟨0, Finset.mem_insert_self _ _⟩, fun x h => Finset.le_max' _ x h⟩
  have tn : t < n := by
    rcases Finset.mem_insert.1 tS with e | e
    · omega
    · exact (Finset.mem_filter.1 e).2
  obtain ⟨r, m, e, p, q⟩ := ih t tn
  have le : ∀ i : Fin r, ∑ l with l < i, m l ≤ t := fun i => by
    rw [e]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨r + 1, Fin.snoc m (n - t), ?_, ?_, fun j a b => ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; omega
    · simp only [Fin.snoc_castSucc]; exact p i
  rcases lt_trichotomy j t with h | h | h
  · rw [q j a h]
    constructor
    · rintro ⟨i, w⟩
      exact ⟨i.castSucc, by rw [sumCast]; exact w⟩
    · rintro ⟨i, w⟩
      revert w
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro w
        rw [sumLast, ← e] at w
        omega
      · intro w
        rw [sumCast] at w
        exact ⟨i, w⟩
  · subst h
    constructor
    · intro _
      exact ⟨Fin.last r, by rw [sumLast]; exact e⟩
    · intro _
      rcases Finset.mem_insert.1 tS with w | w
      · omega
      · exact (Finset.mem_filter.1 w).1
  · constructor
    · intro w
      have := ub j (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨w, b⟩))
      omega
    · rintro ⟨i, w⟩
      revert w
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro w
        rw [sumLast, ← e] at w
        omega
      · intro w
        rw [sumCast] at w
        have := le i
        omega
section main
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def consistsOfCutInvariantForms (c : Finset ℕ) (V : Submodule ℂ (Fa K n)) : Prop := ∀ f ∈ V, Fin' f ∧ Mod f ∧ ZfS f ∧ InC c f
variable (al : Alg) (M : ∀ j, Avg K (RamanujanSelberg.Blk n j)) (T : ∀ _ : ℕ, Fa K n →ₗ[ℂ] Fa K n)
  (hT : ∀ j f, Fin' f → T j f = cterm (M j) f ∧ Fin' (T j f) ∧ (Mod f → Mod (T j f)) ∧ ∀ A ∈ Ops K n, T j (A f) = A (T j f))
  (hZ : ∀ j (V : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule V → (∀ f ∈ V, Fin' f) → ∀ f ∈ V, ZfS f → ZfS (T j f))
  (hB : ∀ (c : Finset ℕ) j (f : Fa K n), Continuous f → InC c f → InC (insert j c) (cterm (M j) f))
include al hT hZ hB
theorem stepOne {c : Finset ℕ} {W V : Submodule ℂ (Fa K n)} (I : IsIrreducibleSubquotient (Ops K n) W V) (g : consistsOfCutInvariantForms c V) (j : ℕ) :
    ∃ W' V', IsIsomorphicIrreducibleSubquotient (Ops K n) W V W' V' ∧ (consistsOfCutInvariantForms (insert j c) V' ∨ (V' ≤ V ∧ ∀ f ∈ V', cterm (M j) f = 0)) := by
  have ln : Line (Ops K n) V := ScalarSubquotient.line_ops fun φ h => (g φ h).1.sm
  rcases (al (Fa K n) (Ops K n) W V I).2.2.2.1 (T j) ln (fun A a φ h => (hT j φ (g φ h).1).2.2.2 A a) with r | r
  · refine ⟨_, _, r, .inl ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, b, d, -⟩ := hT j f (g f hf).1
    obtain ⟨x, y, z, u⟩ := g f hf
    exact ⟨b, d y, hZ j V (ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.2 I.2.1) (fun f h => (g f h).1) f hf z, by
      rw [a]; exact hB c j f (Cen.fin_cont x) u⟩
  · refine ⟨_, _, r, .inr ⟨inf_le_left, fun f hf => ?_⟩⟩
    rw [← (hT j f (g f hf.1).1).1]
    exact hf.2
theorem stepIn (c S : Finset ℕ) : ∀ {W V : Submodule ℂ (Fa K n)}, IsIrreducibleSubquotient (Ops K n) W V → consistsOfCutInvariantForms c V →
    ∃ c' W' V', IsIsomorphicIrreducibleSubquotient (Ops K n) W V W' V' ∧ consistsOfCutInvariantForms c' V' ∧
      ((c' = c ∧ ∀ j ∈ S, ∀ f ∈ V', cterm (M j) f = 0) ∨ ∃ j ∈ S, c' = insert j c) := by
  induction S using Finset.induction_on with
  | empty =>
    intro W V I g
    exact ⟨c, W, V, (al _ _ W V I).1, g, .inl ⟨rfl, by simp⟩⟩
  | insert a S _ ih =>
    intro W V I g
    obtain ⟨c', W', V', r, g', o⟩ := ih I g
    rcases o with ⟨rfl, v⟩ | ⟨j, hj, e⟩
    · obtain ⟨W'', V'', r', o⟩ := stepOne al M T hT hZ hB r.1 g' a
      have rr := (al _ _ W V I).2.1 _ _ _ _ r r'
      rcases o with o | ⟨l, v'⟩
      · exact ⟨_, _, _, rr, o, .inr ⟨a, Finset.mem_insert_self _ _, rfl⟩⟩
      · refine ⟨c', _, _, rr, fun f h => g' f (l h), .inl ⟨rfl, fun j hj f hf => ?_⟩⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact v' f hf
        · exact v j hj f (l hf)
    · exact ⟨c', W', V', r, g', .inr ⟨j, Finset.mem_insert_of_mem hj, e⟩⟩
theorem stepOut (N : ℕ) : ∀ (c : Finset ℕ) {W V : Submodule ℂ (Fa K n)}, (Finset.Ioo 0 n \ c).card ≤ N →
    IsIrreducibleSubquotient (Ops K n) W V → consistsOfCutInvariantForms c V → ∃ c' W' V', IsIsomorphicIrreducibleSubquotient (Ops K n) W V W' V' ∧ consistsOfCutInvariantForms c' V' ∧
      ∀ j ∈ Finset.Ioo 0 n \ c', ∀ f ∈ V', cterm (M j) f = 0 := by
  induction N with
  | zero =>
    intro c W V h I g
    obtain ⟨c', W', V', r, g', o⟩ := stepIn al M T hT hZ hB c (Finset.Ioo 0 n \ c) I g
    rcases o with ⟨rfl, v⟩ | ⟨j, hj, -⟩
    · exact ⟨c', W', V', r, g', v⟩
    · have := Finset.card_pos.2 ⟨j, hj⟩
      omega
  | succ N ih =>
    intro c W V h I g
    obtain ⟨c', W', V', r, g', o⟩ := stepIn al M T hT hZ hB c (Finset.Ioo 0 n \ c) I g
    rcases o with ⟨rfl, v⟩ | ⟨j, hj, rfl⟩
    · exact ⟨_, W', V', r, g', v⟩
    · have lt : (Finset.Ioo 0 n \ insert j c).card < (Finset.Ioo 0 n \ c).card := by
        rw [Finset.sdiff_insert]; exact Finset.card_erase_lt_of_mem hj
      obtain ⟨c'', W'', V'', r', g'', v⟩ := ih _ (by omega) r.1 g'
      exact ⟨c'', W'', V'', (al _ _ W V I).2.1 _ _ _ _ r r', g'', v⟩
end main
end ConstantTermDescent
theorem desc : Desc' := by
  intro al av ca cb cc K _ _ n W V R
  obtain ⟨I0, P⟩ := R
  have I := ScalarSubquotient.irr_iff.1 I0
  have M : ∀ j, Avg K (RamanujanSelberg.Blk n j) := fun j => (av K _).1.some
  obtain ⟨c1, c2⟩ := ca K n
  choose T hT using fun j => c1 j (M j)
  have g0 : ConstantTermDescent.consistsOfCutInvariantForms ∅ V := fun f h => ⟨(P f h).1.toFin', (P f h).1.mod,
    (c2 V I0.2.1 fun f h => (P f h).1.toFin').1 f h (P f h).2, fun γ _ g => (P f h).1.inv γ g, by simp⟩
  obtain ⟨c, W', V', r, g, v⟩ := ConstantTermDescent.stepOut al M T hT
    (fun j V s F f hf z => (c2 V s F).2 (T j) (fun f h => ⟨(hT j f h).2.1, (hT j f h).2.2.2⟩) f hf z)
    (fun c j f => cb av K n c j (M j) f) _ ∅ le_rfl I g0
  obtain ⟨k, m, h, p, q⟩ := ConstantTermDescent.cutsEx c n
  subst h
  refine ⟨k, m, rfl, W', V', p, r, fun f hf => ?_⟩
  obtain ⟨a, b, d, u⟩ := g f hf
  obtain ⟨x, y, z⟩ := cc av K k m p c f (Cen.fin_cont a) u q fun j j0 j1 jc =>
    ⟨M j, v j (Finset.mem_sdiff.2 ⟨Finset.mem_Ioo.2 ⟨j0, j1⟩, jc⟩) f hf⟩
  exact ⟨a, b, d, x, y, z⟩
end AutomorphicRepComparison.V
