import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isobaricSupport_add_eq {K : Fld} [NumberField K] (A B : Isob K) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v := by
  simp [isobaricSupport, Multiset.add_bind]
theorem exactInductionAtSplit_zero (h : k ≤ k') : ExactInductionAtSplit h (0 : Isob k') (0 : Isob k) := fun v e _ => by simp [isobaricSupport]
theorem exactBaseChange_zero (h : k ≤ k') : IsExactAtSplitPlaces h (0 : Isob k) (0 : Isob k') := fun v w e _ => by simp [isobaricSupport]
theorem exactInductionAtSplit_add {h : k ≤ k'} {B1 B2 : Isob k'} {A1 A2 : Isob k} (e1 : ExactInductionAtSplit h B1 A1) (e2 : ExactInductionAtSplit h B2 A2) :
    ExactInductionAtSplit h (B1 + B2) (A1 + A2) := fun v e he => by
  rw [isobaricSupport_add_eq, e1 v e he, e2 v e he, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [isobaricSupport_add_eq, Multiset.map_add]
theorem exactBaseChange_add {h : k ≤ k'} {A1 A2 : Isob k} {B1 B2 : Isob k'} (e1 : IsExactAtSplitPlaces h A1 B1) (e2 : IsExactAtSplitPlaces h A2 B2) :
    IsExactAtSplitPlaces h (A1 + A2) (B1 + B2) := fun v w e he => by
  rw [isobaricSupport_add_eq, e1 v w e he, e2 v w e he, isobaricSupport_add_eq, Multiset.map_add]
theorem unit_zero' {K : Fld} [NumberField K] : AutomorphicTensorProduct.Unit (0 : Isob K) := fun _ h => absurd h (Multiset.notMem_zero _)
theorem hasAutomorphicInduction_sum (hW : WeakLiftFormalProperties) (h : k ≤ k') (hc : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction h {b}) :
    ∀ B : Isob k', AutomorphicTensorProduct.Unit B → HasAutomorphicInduction h B := by
  intro B
  induction B using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, unit_zero', isWeakInduction_zero h, exactInductionAtSplit_zero h⟩
  | cons b B ih =>
    intro uB
    obtain ⟨A1, u1, w1, e1⟩ := hc b (uB b (Multiset.mem_cons_self b B))
    obtain ⟨A2, u2, w2, e2⟩ := ih (unit_le uB (Multiset.le_cons_self B b))
    refine ⟨A1 + A2, unit_add u1 u2, ?_, ?_⟩
    · have := ((hW k k' h A1 A2 {b} B).1 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have := exactInductionAtSplit_add e1 e2
      rwa [Multiset.singleton_add] at this
theorem hasBaseChange_of_unitary_of_cusp (hW : WeakLiftFormalProperties) (h : k ≤ k') (hc : ∀ a : CF k, a.f.Unitary → HasBaseChange h {a}) :
    ∀ A : Isob k, AutomorphicTensorProduct.Unit A → HasBaseChange h A := by
  intro A
  induction A using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, unit_zero', weakBaseChange_zero₃ h, exactBaseChange_zero h⟩
  | cons a A ih =>
    intro uA
    obtain ⟨B1, u1, w1, e1⟩ := hc a (uA a (Multiset.mem_cons_self a A))
    obtain ⟨B2, u2, w2, e2⟩ := ih (unit_le uA (Multiset.le_cons_self A a))
    refine ⟨B1 + B2, unit_add u1 u2, ?_, ?_⟩
    · have := ((hW k k' h {a} A B1 B2).2 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have := exactBaseChange_add e1 e2
      rwa [Multiset.singleton_add] at this
theorem not_splitIn_of {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' d s σ η) (hd : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : ov C.le v = {w}) : ¬ SplitIn C.le v := by
  intro hs
  have e : {w' | und C.le w' = v} = {w} := by
    ext w'; rw [Set.mem_ofPred_eq, ← mem_placesOver₅, hv, Finset.mem_singleton, Set.mem_singleton_iff]
  unfold SplitIn at hs
  rw [e, Set.ncard_singleton, AutomorphicTensorProduct.relfinrank_cyc C hd] at hs
  exact hd.one_lt.ne hs
theorem strong_all (hAI0 : InductionExistsSplitOrSpherical) (hBC0 : BC0) (hF : CyclicLiftsFromCuspidalCase) {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) (uk : IsUnramifiedCMField k) (uk' : IsUnramifiedCMField k')
    (hst : Strong C.le) : (∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}) ∧ (∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) ∧
      Formal C := by
  have ai : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b} := fun b ub =>
    hAI0 k k' d s σ η C hd uk uk' b ub fun v w hv => Or.inl (hst v (not_splitIn_of C hd hv))
  have bc : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a} := fun a ua =>
    hBC0 k k' d s σ η C hd uk uk' ai a ua fun v hv => Or.inl (hst v hv)
  exact ⟨ai, bc, hF k k' d s σ η C hd ai bc⟩
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem exactInductionAtSplit_of_isWeakInduction (hP : P1) (C : CycExt k k' d s σ η) (hd : d.Prime) (hAI : ∀ B : Isob k', AutomorphicTensorProduct.Unit B → HasAutomorphicInduction C.le B)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w : IsWeakAutomorphicInduction C.le A' A) : ExactInductionAtSplit C.le A' A := by
  obtain ⟨A'', u'', w'', e''⟩ := hAI A' uA'
  obtain ⟨b1, s1⟩ := (predicate_iff_characterization C hd hP uA uA').1 w
  obtain ⟨b2, s2⟩ := (predicate_iff_characterization C hd hP u'' uA').1 w''
  have e := twistOrbitSum_eq_of_same_weakBaseChange C hd hP uA u'' (unit_orb σ d uA') b1 b2
  rw [twistOrbitSum_of_twist_stable s1, twistOrbitSum_of_twist_stable s2] at e
  rw [nsmul_cancel hd.pos e]; exact e''
theorem exactBaseChange_of_weakBaseChange (hS : UnitaryIsobaricStrongMultiplicityOne) (C : CycExt k k' d s σ η) (hBC : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → HasBaseChange C.le A)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w : WBC C.le A A') : IsExactAtSplitPlaces C.le A A' := by
  obtain ⟨A'', u'', w'', e''⟩ := hBC A uA
  rw [weakBaseChange_unique₄ hS C.le uA' u'' w w'']; exact e''
end BaseChangeAndInduction.TwistActionPoleCount
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct TwistActionPoleCount
theorem cm_all' (hAIc : AIc) (hBCc : BCc) (hL : LocSph) (hF : CyclicLiftsFromCuspidalCase) (hP : P1) (hS : UnitaryIsobaricStrongMultiplicityOne) (hW : WeakLiftFormalProperties) :
    BCw ∧ AIw ∧ Desc ∧ WeakLiftSplitExactness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k k' _ _ d s σ η C hd _ _ uk uk'
    exact hasBaseChange_of_unitary_of_cusp hW C.le (hBCc k k' d s σ η C hd uk uk')
  · intro k k' _ _ d s σ η C hd _ _ uk uk'
    exact hasAutomorphicInduction_sum hW C.le (hAIc k k' d s σ η C hd uk uk')
  · intro k k' _ _ d s σ η C hd _ _ uk uk'
    exact hF k k' d s σ η C hd (hAIc k k' d s σ η C hd uk uk') (hBCc k k' d s σ η C hd uk uk')
  · intro k k' _ _ d s σ η C hd _ _ uk uk' A A' uA uA'
    have ai := hasAutomorphicInduction_sum hW C.le (hAIc k k' d s σ η C hd uk uk')
    have bc := hasBaseChange_of_unitary_of_cusp hW C.le (hBCc k k' d s σ η C hd uk uk')
    refine ⟨exactInductionAtSplit_of_isWeakInduction hP C hd ai uA uA', fun w => ?_⟩
    have ex := exactBaseChange_of_weakBaseChange hS C bc uA uA' w
    exact ⟨ex, hL k k' d s σ η C hd uk uk' A A' uA uA' w ex⟩
end BaseChangeAndInduction
end
end
