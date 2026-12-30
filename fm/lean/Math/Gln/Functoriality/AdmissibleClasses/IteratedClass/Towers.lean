import Gln.Functoriality.AdmissibleClasses.IteratedClass.SolubleExtensions
import Gln.Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.Q
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts TPw IsTensorAt PrimeCyclicTowerLe HasFiniteLevel₅ MatchesAlmostEverywhere₂ Sol)
open SolubleTowers.N (wS IsExactInduction IsExactBaseChange₂ IsExactTensor AIx BCx TPx)
inductive CyclicAlternatingTower : Fld → Fld → Prop
  | refl (k : Fld) : CyclicAlternatingTower k k
  | cyc (k k' k'' : Fld) [NumberField k'] [NumberField k''] (d : ℕ) (s σ η) (C : CycExt k' k'' d s σ η) :
      CyclicAlternatingTower k k' → d.Prime → CyclicAlternatingTower k k''
  | alt (k k' K L : Fld) [NumberField k'] [NumberField K] [NumberField L] (X : E.A5 k' K L) : CyclicAlternatingTower k k' → CyclicAlternatingTower k L
def Tr (k K : Fld) [NumberField k] [NumberField K] : Prop := AIx k K ∧ BCx k K
def ClosedUnderA5Steps : Prop := E.ForAllAlternatingExtensions fun k _ L _ _ _ _ => IsRestrictedIterationField k → IsRestrictedIterationField L
def TowerExactLifts : Prop := ∀ (k M : Fld) [NumberField k] [NumberField M], IsRestrictedIterationField k → CyclicAlternatingTower k M → IsRestrictedIterationField M ∧ Tr k M
theorem CyclicAlternatingTower.le {k M : Fld} (t : CyclicAlternatingTower k M) : k ≤ M := by
  induction t with
  | refl => exact le_rfl
  | cyc k' k'' d s σ η C t hd ih => exact ih.trans C.le
  | alt k' K L X t ih => exact ih.trans X.kL
theorem CyclicAlternatingTower.trans {k K M : Fld} (a : CyclicAlternatingTower k K) (b : CyclicAlternatingTower K M) : CyclicAlternatingTower k M := by
  induction b with
  | refl => exact a
  | cyc k' k'' d s σ η C t hd ih => exact .cyc k k' k'' d s σ η C ih hd
  | alt k' K L X t ih => exact .alt k k' K L X ih
theorem CyclicAlternatingTower.cyclicAlternatingTower_of_tower {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) : CyclicAlternatingTower k K := by
  induction t with
  | refl n k => exact .refl k
  | step n k k' k'' d s σ η C t hd ih => exact .cyc k k' k'' d s σ η C ih hd
section
variable {k K M : Fld} [NumberField k] [NumberField K] [NumberField M]
theorem tr_refl : Tr k k :=
  ⟨fun B u => ⟨B, u, (SolubleTowers.SystemsFieldPairs.ind_self (SolubleTowers.M.ws k B B).1).symm⟩, fun A u => ⟨A, u, (SolubleTowers.SystemsFieldPairs.res_self (SolubleTowers.M.ws k A A).1).symm⟩⟩
theorem Tr.trans (a : k ≤ K) (b : K ≤ M) (x : Tr k K) (y : Tr K M) : Tr k M := by
  refine ⟨fun B u => ?_, fun A u => ?_⟩
  · obtain ⟨B₁, u₁, e₁⟩ := y.1 B u
    obtain ⟨B₂, u₂, e₂⟩ := x.1 B₁ u₁
    refine ⟨B₂, u₂, ?_⟩
    rw [e₂, e₁]
    exact ((SolubleTowers.N.syA k K a (rank B) 0 (wS B) 0).2.2.2 M b).1 (SolubleTowers.M.ws M B B).1
  · obtain ⟨A₁, u₁, e₁⟩ := x.2 A u
    obtain ⟨A₂, u₂, e₂⟩ := y.2 A₁ u₁
    refine ⟨A₂, u₂, ?_⟩
    rw [e₂, e₁]
    exact ((SolubleTowers.N.syA k K a 0 0 (wS A) 0).2.2.2 M b).2
theorem tr_cyc (ac : ACa) (xc : ExactCyclicLiftOnClass) {d s σ η} (C : CycExt k K d s σ η) (hd : d.Prime) (g : IsIterationField k) : Tr k K := by
  obtain ⟨ai, bc, -⟩ := ac k K d s σ η C hd trivial
  refine ⟨fun B u => ?_, fun A u => ?_⟩
  · obtain ⟨A, uA, w⟩ := SolubleTowers.SystemsFieldPairs.exists_weakInduction_of_allAutomorphicInduction SolubleTowers.M.I C.le ai B u
    exact ⟨A, (xc k K d s σ η C hd g A B uA u).2 w⟩
  · obtain ⟨A', uA, w⟩ := SolubleTowers.At.exists_unitary_weakBaseChange SolubleTowers.M.I C.le bc A u
    exact ⟨A', (xc k K d s σ η C hd g A A' u uA).1 w⟩
end
theorem tPqUp : IterationClassAscentReduction := by
  intro ac gu xc t4 k K _ n p t
  induction t with
  | refl n k => exact p
  | step n k k' k'' d s σ η C t hd ih =>
    have q := ih p
    exact ⟨gu k' k'' 1 q.1 (.step 0 k' k' k'' d s σ η C (.refl 0 k') hd), t4 k' k'' C.le q.2 (tr_cyc ac xc C hd q.1).1⟩
theorem alternatingFive_pow_eq_one : ∀ g : Equiv.Perm (Fin 5), Equiv.Perm.sign g = 1 → g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by decide +kernel
theorem primitive_thirty_of_alternatingFive {k K L : Fld} (X : E.A5 k K L) : Prim k L 30 := by
  refine ⟨X.kL, by norm_num, _, inferInstance, X.φ, fun g => (X.hL g).symm, fun g => ?_⟩
  have h := alternatingFive_pow_eq_one (X.φ g).1 (Equiv.Perm.mem_alternatingGroup.1 (X.φ g).2)
  have c : ∀ n : ℕ, (X.φ g).1 ^ n = 1 → X.φ g ^ n = 1 := fun n e => Subtype.ext e
  by_cases e : X.φ g = 1
  · exact ⟨by rw [e, one_pow], .inl e⟩
  have key : ∀ p : ℕ, p.Prime → p ∣ 30 → (X.φ g).1 ^ p = 1 → X.φ g ^ 30 = 1 ∧ (X.φ g = 1 ∨ (orderOf (X.φ g)).Prime) := by
    rintro p hp ⟨m, hm⟩ h
    have := Fact.mk hp
    exact ⟨by rw [hm, pow_mul, c p h, one_pow], .inr ((orderOf_eq_prime (c p h) e).symm ▸ hp)⟩
  rcases h with h | h | h | h
  · exact absurd (Subtype.ext h) e
  · exact key 2 Nat.prime_two (by norm_num) h
  · exact key 3 Nat.prime_three (by norm_num) h
  · exact key 5 Nat.prime_five (by norm_num) h
theorem isPrimitiveLiftingStep_of_exactBaseChange {k K : Fld} [NumberField k] [NumberField K] (xb : ExactBaseChangeSpherical) (h : k ≤ K) {N : ℕ} (p : Prim k K N) (t : Tr k K) : IsPrimitiveLiftingStep h N := by
  refine ⟨p, fun B u => ?_, fun A u => ?_⟩
  · obtain ⟨A, x⟩ := t.1 B u
    exact ⟨A, x.1, (SolubleTowers.M.xw k K h A B).1 u x⟩
  · obtain ⟨A', x⟩ := t.2 A u
    exact ⟨A', x.1, fun w _ s => xb k K h A A' u x w s⟩
theorem closedUnderAlternatingSteps_of_ascent (f : E.A5F) (xb : ExactBaseChangeSpherical) (tu : TensorProductAscent) (t4 : ClassPropertyAscends) (up : Up IsRestrictedIterationField) (th : E.ThmA IsRestrictedIterationField) : ClosedUnderA5Steps := by
  intro k K L _ _ _ X p
  refine ⟨?_, t4 k L X.kL p.2 (th k K L X p).2.1⟩
  obtain ⟨F, _, t⟩ := p.1
  refine ⟨F, inferInstance, tu F k L 30 t ⟨X.kL, fun Y k' L' _ _ h sY e e' => ?_⟩⟩
  subst e
  obtain ⟨-, n, tw⟩ := solQ.2.2.1 k Y sY
  obtain ⟨-, Z, -⟩ := (f k K L X).2.2.2.2 _ n tw
  have eL : L ⊔ (k ⊔ Y) = L' := by rw [e', ← sup_assoc, sup_eq_left.2 X.kL]
  subst eL
  have : NumberField (K ⊔ (k ⊔ Y) : Fld) := (SolubleTowers.twF.2.2.2.2.2.2 K _).choose
  exact isPrimitiveLiftingStep_of_exactBaseChange xb h (primitive_thirty_of_alternatingFive Z) (th _ _ _ Z (up k _ n p tw)).2
theorem towerExactLifts_of_closedUnderAlternatingSteps (ac : ACa) (xc : ExactCyclicLiftOnClass) (up : Up IsRestrictedIterationField) (a5 : ClosedUnderA5Steps) (th : E.ThmA IsRestrictedIterationField) : TowerExactLifts := by
  intro k M _ nM p t
  induction t generalizing nM with
  | refl => exact ⟨p, tr_refl⟩
  | cyc k' k'' d s σ η C t hd ih =>
    obtain ⟨q, x⟩ := ih
    exact ⟨up k' k'' 1 q (.step 0 k' k' k'' d s σ η C (.refl 0 k') hd), x.trans t.le C.le (tr_cyc ac xc C hd q.1)⟩
  | alt k' K L X t ih =>
    obtain ⟨q, x⟩ := ih
    exact ⟨a5 k' K L X q, x.trans t.le X.kL (th k' K L X q).2⟩
end AdmissibleClasses.Q
