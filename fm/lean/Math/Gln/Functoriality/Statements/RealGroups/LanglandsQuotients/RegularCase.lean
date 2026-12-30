import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.LastBlock
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.DataUnique
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.InfinitePlaces
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsRegularModulo
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (AA kap isInr standardModule_eq_discreteSubmodule PD_empty_eq_PR)
variable {n : ℕ}
theorem um' (um : UmO) {β : SymplecticTransfer.Blocks n} {a ε} (h : Card β a) :
    (Simp (realStandardModule β a ε) → HasUniqueMaximalSubmodule (realStandardModule β a ε)) ∧ (HasUniqueMaximalSubmodule (realStandardModule β a ε) → IsSumIrreducibleGK (realStandardModule β a ε)) ∧
    (IsFinitelyGeneratedGK (realStandardModule β a ε) → realStandardModule β a ε ≠ ⊥ → IsSumIrreducibleGK (realStandardModule β a ε) → HasUniqueMaximalSubmodule (realStandardModule β a ε)) := by
  have le : realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ (ch (fun i => (InducingCharacterData β a ε i).1) fun i => (InducingCharacterData β a ε i).2) := by
    rw [standardModule_eq_discreteSubmodule h]; exact fun f h => h.1
  obtain ⟨-, h2, h3, h4⟩ := um ℝ n _ _ le InducedModule.LanglandsDataUniqueness.gkR
  exact ⟨fun s => (h2 s).2, h3, h4⟩
theorem chars (um : UmO) (d2 : ∀ (n : ℕ) (e : Fin n → ℕ) (u : Fin n → ℂ), (∀ a b, (u a).re = (u b).re) → Simp (PrincipalSeriesSubmodule₂ (ch e u)))
    {β : SymplecticTransfer.Blocks n} {a ε} (h : Card β a) (x : ℝ) (hx : ∀ t, (a t).1.isLeft ∧ (a t).2 = x) : HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  have nil : AA β = ∅ := Set.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨c, w, ha⟩ := isInr h q.ne hq
    have := (hx (β.blk q.a)).1
    rw [ha] at this
    simp at this
  have E := standardModule_eq_discreteSubmodule h ε
  rw [nil, PD_empty_eq_PR] at E
  have re : ∀ i, (InducingCharacterData β a ε i).2.re = x := fun i => by
    rcases ha : a (β.blk i) with ⟨c | c, w⟩
    · have := (hx (β.blk i)).2
      rw [ha] at this
      rw [EU_eq_of_inl ha]
      simpa using this
    · have := (hx (β.blk i)).1
      rw [ha] at this
      simp at this
  refine (um' um h).1 ?_
  rw [E]
  exact d2 n _ _ fun i j => (re i).trans (re j).symm
theorem part1 (tc : TrCore) (ms : PrincipalSeriesMultipliers) (um : UmO) (dI : OneBlockAndEqualRealPartSimple) (hL : LanglandsLemmaTwoBlocks) (r : ℕ) :
    ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n), β.r = r → ∀ a ε, Card β a → (Antitone fun i => (a i).2) → Peel β a ε →
      HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  induction r with
  | zero =>
    intro n β e a ε h an P
    exact chars um dI.2 h 0 fun t => by have := t.isLt; omega
  | succ r ih =>
    rintro n ⟨r', f, hf, sf⟩ e a ε h an P
    have e' : r' = r + 1 := e
    subst e'
    cases n with
    | zero => obtain ⟨x, -⟩ := sf 0; exact x.elim0
    | succ m =>
      rcases P (Fin.last m) (fun c l => absurd l (not_lt.2 (Fin.le_last c))) with L | R
      · by_cases r0 : r = 0
        · subst r0
          exact (um' um h).1 (dI.1 _ _ _ _ h rfl)
        · obtain ⟨j, hj, H⟩ := ex_cut f hf sf
          have U := ih j (tau f hf sf hj H) rfl (fun t => a t.castSucc) (fun t => ε t.castSucc) (card_tau h)
            (fun i i' l => an (Fin.castSucc_le_castSucc_iff.2 l)) (peel_tau P)
          have U0 := lq_step hL dI.1 hj H h an (Nat.pos_of_ne_zero r0) U
          have ne0 : realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε) ≠ ⊥ := fun e => by
            obtain ⟨R, hR, -⟩ := U0
            rw [e] at hR
            exact not_lt_bot hR
          exact (um' um h).2.2 (InducedModule.LanglandsDataUniqueness.isFinitelyGeneratedGK_stdR InducedModule.flat InducedModule.principalSeriesFinitelyGenerated_holds h) (up_ne ms h ne0)
            (up_pair tc ms h L ((um' um (card_a0 h)).2.1 U0))
      · refine chars um dI.2 h (a (f (Fin.last m))).2 fun t => R t ?_
        show t ≤ f (Fin.last m)
        rw [f_last f hf sf]
        exact Fin.le_last t
end InducedModule.IsRegularModulo
theorem InducedModule.regularUniqueQuotientImplication_holds : InducedModule.RegularUniqueQuotientImplication := fun tc ms ev um dI hL => by
  have P1 : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, InducedModule.Card β a → (Antitone fun i => (a i).2) → InducedModule.Peel β a ε →
      InducedModule.HasUniqueMaximalSubmodule (AutomorphicRepresentationsGL.realStandardModule β a ε) := fun n β a ε => InducedModule.IsRegularModulo.part1 tc ms um dI hL _ n β rfl a ε
  refine ⟨P1, fun n φ x hx hh β a ε h e => ?_⟩
  subst e
  have mem : ∀ i, a i ∈ Finset.univ.val.map a := fun i =>
    Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hx' : ∀ i, (a i).2 = x := fun i => hx _ (mem i)
  refine P1 n β a ε h (fun i i' _ => (hx' i').le.trans (hx' i).ge) fun b hb => ?_
  rcases hh with N | Lf
  · left
    intro c hc e
    rw [InducedModule.Flat.exponents_restrict_eq_map_blockExponents ε h] at N
    exact hc.ne (Multiset.inj_on_of_nodup_map N c (Finset.mem_univ c) b (Finset.mem_univ b) e)
  · right
    intro t ht
    exact ⟨Lf _ (mem t), (hx' t).trans (hx' _).symm⟩
end
