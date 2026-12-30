import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.OneLevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem oneFibre_CT_holds : CountableDetectingSet := by
  classical
  intro p _ Y E _ _ _ _ _ _ j κ W jc ji jk
  have kc : Continuous fun z : E × Y.Q => κ z.1 z.2 := by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    exact (show Continuous fun z : E × Y.Q => z.1 * j z.2 * z.1⁻¹ by fun_prop).congr fun z => (jk _ _).symm
  obtain ⟨N, hN⟩ := SurfaceActionLimitTower.C.one_chain (sg_tp_generators Y)
  let I : OpenSubgroup Y.Q → E → Y.Q → Prop := fun U e q => ∀ y, (q * y * q⁻¹)⁻¹ * κ e y ∈ U
  have o1 : ∀ U q, IsClosed {e | ¬ I U e q} := fun U q => by
    convert isClosedMap_fst_of_compactSpace _ (U.isOpen.isClosed_compl.preimage (show Continuous fun z : E × Y.Q => (q * z.2 * q⁻¹)⁻¹ * κ z.1 z.2 by fun_prop))
    ext e
    simp [I]
  have o2 : ∀ e, (∀ l, ∃ q, I (N l) e q) → ∃ q, κ e = MulAut.conj q := fun e h => by
    have cl : ∀ U, IsClosed {q | I U e q} := fun U => by
      simp only [I, Set.ofPred_forall]
      exact isClosed_iInter fun y => U.isClosed.preimage (show Continuous fun q : Y.Q => (q * y * q⁻¹)⁻¹ * κ e y by fun_prop)
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun U => {q | I U e q})
      (fun U V => ⟨U ⊓ V, fun q h y => (h y).1, fun q h y => (h y).2⟩) (fun U => by
        obtain ⟨l, hl⟩ := (hN U).exists
        exact (h l).imp fun q h y => hl (h y)) (fun U => (cl U).isCompact) cl
    refine ⟨q, MulEquiv.ext fun y => (inv_mul_eq_one.1 (by_contra fun n => ?_)).symm⟩
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (q * y * q⁻¹)⁻¹ * κ e y)) (Ne.symm n)
    exact hU (Set.mem_iInter.1 hq U.toOpenSubgroup y) rfl
  have kp : ∀ e, ∀ y ∈ CoordinateIntegralClosure W.K W.t, W.Φ e y ∈ CoordinateIntegralClosure W.K W.t := fun e y m => map_mem_integralElements_of_mem_range (W.Φ e : W.N →+* W.N) (fun a => ⟨a, (W.Φ e).commutes a⟩)
    (fun i => ⟨i, ((W.fix _).2 (subset_adjoin _ _ (.inl ⟨i, rfl⟩)) e).symm⟩) m
  let X := Σ n : ℕ, Fin n → CoordinateIntegralClosure W.K W.t × CoordinateIntegralClosure W.K W.t
  let O : X → Set E := fun x => {e | ∑ l, (x.2 l).1.1 * (W.Φ e (x.2 l).2 - (x.2 l).2) = 1}
  have o3 : ∀ x, IsOpen (O x) := fun x => isOpen_iff_forall_mem_open.2 fun e h => ⟨⋂ l, (fun a => e⁻¹ * a) ⁻¹' {a | W.Φ a (x.2 l).2 = (x.2 l).2}, fun a m => by
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
      have := congrArg (W.Φ e) (Set.mem_iInter.1 m l)
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at this
      rw [this], isOpen_iInter_of_finite fun l => (W.opn _).preimage (by fun_prop), by simp⟩
  have o4 : ∀ e, (¬ ∃ q, κ e = MulAut.conj q) → ∃ x, e ∈ O x := fun e n => by
    have : Ideal.span (Set.range fun y : CoordinateIntegralClosure W.K W.t => (⟨_, kp e _ y.2⟩ - y : CoordinateIntegralClosure W.K W.t)) = ⊤ := by_contra fun h => n (W.un _ h e fun y z a => Ideal.subset_span ⟨y, congrArg (· - y) (Subtype.ext a.symm)⟩)
    obtain ⟨m, f, g, h⟩ := Submodule.mem_span_set'.1 (this.ge (Submodule.mem_top (x := 1)))
    choose y hy using fun l => (g l).2
    refine ⟨⟨m, fun l => (f l, y l)⟩, ?_⟩
    simpa [← hy, O] using congrArg Subtype.val h
  have o5 : ∀ l, ∃ s : Finset X, ⋂ q, {e | ¬ I (N l) e q} ⊆ ⋃ x ∈ s, O x := fun l => (isClosed_iInter (o1 _)).isCompact.elim_finite_subcover O o3 fun e h =>
    Set.mem_iUnion.2 (o4 e fun ⟨q, a⟩ => Set.mem_iInter.1 h q fun y => by simp [a, mul_assoc])
  choose s hs using o5
  refine ⟨⋃ l, ⋃ x ∈ s l, ⋃ i, {(x.2 i).1.1, (x.2 i).2.1}, Set.countable_iUnion fun l => (s l).countable_toSet.biUnion fun x _ => Set.countable_iUnion fun i => (Set.toFinite _).countable, ?_, fun e => ?_⟩
  · simp only [Set.mem_iUnion]
    rintro z ⟨l, x, -, i, rfl | rfl⟩ <;> exact Subtype.prop _
  · refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨l, hl⟩ := not_forall.1 (mt (o2 e) n)
    obtain ⟨x, m, h⟩ := Set.mem_iUnion₂.1 (hs l (Set.mem_iInter.2 (not_exists.1 hl)))
    simp only [Set.mem_iUnion]
    exact ⟨x.1, _, _, fun i => ⟨⟨l, x, m, i, .inl rfl⟩, l, x, m, i, .inr rfl⟩, h⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
