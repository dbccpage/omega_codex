import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
variable {K N : Type} [Field K] [Field N] [Algebra K N]
def eventuallyCountableSubfield (P : Subfield K → Prop) : Prop := ∃ c : Set K, c.Countable ∧ ∀ K₀ : Subfield K, c ⊆ K₀ → P K₀
theorem eventuallyCountableSubfield_mono {P Q : Subfield K → Prop} (h : eventuallyCountableSubfield P) (f : ∀ K₀, P K₀ → Q K₀) : eventuallyCountableSubfield Q :=
  let ⟨c, hc, H⟩ := h; ⟨c, hc, fun K₀ h => f _ (H K₀ h)⟩
theorem eventuallyCountableSubfield_and {P Q : Subfield K → Prop} (h : eventuallyCountableSubfield P) (h' : eventuallyCountableSubfield Q) : eventuallyCountableSubfield fun K₀ => P K₀ ∧ Q K₀ :=
  let ⟨c, hc, H⟩ := h; let ⟨c', hc', H'⟩ := h'
  ⟨c ∪ c', hc.union hc', fun K₀ h => ⟨H K₀ (Set.subset_union_left.trans h), H' K₀ (Set.subset_union_right.trans h)⟩⟩
theorem eventuallyCountableSubfield_forall {ι : Type} {s : Set ι} (hs : s.Countable) {P : ι → Subfield K → Prop} (h : ∀ i ∈ s, eventuallyCountableSubfield (P i)) :
    eventuallyCountableSubfield fun K₀ => ∀ i ∈ s, P i K₀ := by
  choose! A hA H using h
  exact ⟨⋃ i ∈ s, A i, hs.biUnion hA, fun K₀ h i hi => H i hi K₀ ((Set.subset_biUnion_of_mem hi).trans h)⟩
theorem eventuallyCountableSubfield_mem_adjoin₂ (T : Set N) (y : N) (hy : y ∈ adjoin K T) : eventuallyCountableSubfield fun K₀ : Subfield K => y ∈ adjoin K₀ T := by
  induction hy using adjoin_induction with
  | mem y hy => exact ⟨∅, Set.countable_empty, fun k0 _ => subset_adjoin _ _ hy⟩
  | algebraMap c => exact ⟨{c}, Set.countable_singleton c, fun k0 h => (adjoin k0 T).algebraMap_mem ⟨c, h rfl⟩⟩
  | add y z _ _ hy hz => exact eventuallyCountableSubfield_mono (eventuallyCountableSubfield_and hy hz) fun _ h => add_mem h.1 h.2
  | inv y _ hy => exact eventuallyCountableSubfield_mono hy fun _ h => inv_mem h
  | mul y z _ _ hy hz => exact eventuallyCountableSubfield_mono (eventuallyCountableSubfield_and hy hz) fun _ h => mul_mem h.1 h.2
theorem eventuallyCountableSubfield_mem_adjoin (T : Set N) (y : N) (hy : y ∈ Algebra.adjoin K T) : eventuallyCountableSubfield fun K₀ : Subfield K => y ∈ Algebra.adjoin K₀ T := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact ⟨∅, Set.countable_empty, fun k0 _ => Algebra.subset_adjoin hy⟩
  | algebraMap c => exact ⟨{c}, Set.countable_singleton c, fun k0 h => (Algebra.adjoin k0 T).algebraMap_mem ⟨c, h rfl⟩⟩
  | add y z _ _ hy hz => exact eventuallyCountableSubfield_mono (eventuallyCountableSubfield_and hy hz) fun _ h => add_mem h.1 h.2
  | mul y z _ _ hy hz => exact eventuallyCountableSubfield_mono (eventuallyCountableSubfield_and hy hz) fun _ h => mul_mem h.1 h.2
theorem isIntegral_of_monic_coeff_mem_range {A B : Type} [CommRing A] [CommRing B] [Algebra A N] [Algebra B N] (z : N) (f : Polynomial A) (hm : f.Monic)
    (hf : Polynomial.eval₂ (algebraMap A N) z f = 0) (h : ∀ n, ∃ b : B, algebraMap B N b = algebraMap A N (f.coeff n)) : IsIntegral B z := by
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap B N)
    (p := f.map (algebraMap A N)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by rw [Polynomial.coeff_map]; exact h n) (hm.map _)
  exact ⟨q, hq', by rw [Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map, hf]⟩
theorem eventuallyCountableSubfield_isAlgebraic (T : Set N) (z : N) (hz : IsAlgebraic (adjoin K T) z) : eventuallyCountableSubfield fun K₀ : Subfield K => IsAlgebraic (adjoin K₀ T) z := by
  obtain ⟨f, hm, hf⟩ := hz.isIntegral
  refine eventuallyCountableSubfield_mono (eventuallyCountableSubfield_forall Set.countable_univ fun n _ => eventuallyCountableSubfield_mem_adjoin₂ T _ (f.coeff n).2) fun K₀ h => ?_
  exact (isIntegral_of_monic_coeff_mem_range z f hm hf fun n => ⟨⟨_, h n trivial⟩, rfl⟩).isAlgebraic
theorem eventuallyCountableSubfield_isIntegral (T : Set N) (z : N) (hz : IsIntegral (Algebra.adjoin K T) z) :
    eventuallyCountableSubfield fun K₀ : Subfield K => IsIntegral (Algebra.adjoin K₀ T) z := by
  obtain ⟨f, hm, hf⟩ := hz
  refine eventuallyCountableSubfield_mono (eventuallyCountableSubfield_forall Set.countable_univ fun n _ => eventuallyCountableSubfield_mem_adjoin T _ (f.coeff n).2) fun K₀ h => ?_
  exact isIntegral_of_monic_coeff_mem_range z f hm hf fun n => ⟨⟨_, h n trivial⟩, rfl⟩
section
variable {E : Type} [Group E] (Φ : E →* (N ≃ₐ[K] N))
def actionStabilizer (z : N) : Subgroup E := (MulAction.stabilizer (N ≃ₐ[K] N) z).comap Φ
theorem actionStabilizer_mem (z : N) (e : E) : e ∈ actionStabilizer Φ z ↔ Φ e z = z := Iff.rfl
theorem out_apply_eq_of_le_actionStabilizer (H : Subgroup E) (z : N) (h : H ≤ actionStabilizer Φ z) (e : E) : Φ (e : E ⧸ H).out z = Φ e z := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H e
  rw [hu, map_mul, AlgEquiv.mul_apply, (actionStabilizer_mem Φ z u).1 (h u.2)]
theorem finite_orbit_of_finiteIndex_actionStabilizer (z : N) [(actionStabilizer Φ z).FiniteIndex] : (Set.range fun e => Φ e z).Finite :=
  (Set.finite_range fun q : E ⧸ actionStabilizer Φ z => Φ q.out z).subset (by
    rintro _ ⟨e, rfl⟩; exact ⟨e, out_apply_eq_of_le_actionStabilizer Φ _ z le_rfl e⟩)
theorem action_fixes_sum_over_cosets (H : Subgroup E) [Fintype (E ⧸ H)] (z : N) (h : H ≤ actionStabilizer Φ z) (e : E) :
    Φ e (∑ q : E ⧸ H, Φ q.out z) = ∑ q : E ⧸ H, Φ q.out z := by
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm e) _ _ fun q => ?_
  have : (MulAction.toPerm e q : E ⧸ H) = (e * q.out : E) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [this, out_apply_eq_of_le_actionStabilizer Φ H z h, map_mul, AlgEquiv.mul_apply]
theorem mem_of_mem_span_of_fixed_by_averaging [CharZero N] (hf : ∀ z, (actionStabilizer Φ z).FiniteIndex) {k : Type} [Field k] [Algebra k N] (F : IntermediateField k N)
    (hF : ∀ z ∈ F, ∀ e, Φ e z = z) (P : Subfield N) (hP : ∀ z ∈ P, ∀ e, Φ e z ∈ P) (hPF : ∀ z ∈ P, (∀ e, Φ e z = z) → z ∈ F)
    (z : N) (hz : z ∈ Submodule.span F (P : Set N)) (h : ∀ e, Φ e z = z) : z ∈ F := by
  have key : ∃ U : Subgroup E, U.FiniteIndex ∧ ∀ (H : Subgroup E) [Fintype (E ⧸ H)], H ≤ U → ∑ q : E ⧸ H, Φ q.out z ∈ F := by
    clear h
    induction hz using Submodule.span_induction with
    | mem y hy => exact ⟨_, hf y, fun H _ hH => hPF _ (sum_mem fun q _ => hP y hy _) (action_fixes_sum_over_cosets Φ H y hH)⟩
    | zero => exact ⟨⊤, inferInstance, fun H _ _ => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨U, hU, hy⟩ := hy
      obtain ⟨V, hV, hz⟩ := hz
      refine ⟨U ⊓ V, inferInstance, fun H _ hH => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      exact add_mem (hy H (hH.trans inf_le_left)) (hz H (hH.trans inf_le_right))
    | smul a y _ hy =>
      obtain ⟨U, hU, hy⟩ := hy
      refine ⟨U, hU, fun H _ hH => ?_⟩
      have : ∀ e, Φ e (a • y) = a.1 * Φ e y := fun e => by
        rw [show a • y = a.1 * y from rfl, map_mul, hF a.1 a.2]
      simp only [this, ← Finset.mul_sum]
      exact mul_mem a.2 (hy H hH)
  obtain ⟨U, hU, key⟩ := key
  let := Fintype.ofFinite (E ⧸ U)
  have h1 := key U le_rfl
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h1
  have h2 : (Fintype.card (E ⧸ U) : N) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := mul_mem (inv_mem (IntermediateField.natCast_mem F (Fintype.card (E ⧸ U)))) h1
  rwa [inv_mul_cancel_left₀ h2] at this
end
theorem countable_subfield_closure₂ (s : Set N) (hs : s.Countable) : (Subfield.closure s : Set N).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable] at hs ⊢
  exact (Subfield.cardinalMk_closure_le_max s).trans (max_le hs le_rfl)
theorem oneFibre_SB_holds : SubfieldOverSmallConstants := by
  intro p _ Y E _ _ _ _ _ _ j κ W _ _ _ D hD
  have : CharZero W.K := RingHom.charZero (algebraMap W.K W.k)
  have : CharZero W.N := charZero_of_injective_algebraMap (algebraMap W.K W.N).injective
  have hf : ∀ z, (actionStabilizer W.Φ z).FiniteIndex := fun z => by
    have := Subgroup.quotient_finite_of_isOpen (actionStabilizer W.Φ z) (W.opn z)
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨D', hc, hsub, hst⟩ : ∃ D' : Set W.N, D'.Countable ∧ D ∪ (Set.range W.t ∪ W.S) ⊆ D' ∧ ∀ z ∈ D', ∀ e, W.Φ e z ∈ D' := by
    refine ⟨⋃ z ∈ D ∪ (Set.range W.t ∪ W.S), Set.range fun e => W.Φ e z,
      (hD.union ((Set.countable_range _).union W.S.countable_toSet)).biUnion fun z _ => (finite_orbit_of_finiteIndex_actionStabilizer W.Φ z).countable,
      fun z hz => Set.mem_biUnion hz ⟨1, by simp⟩, fun z hz e => ?_⟩
    obtain ⟨y, hy, a, rfl⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_biUnion hy ⟨e * a, by simp⟩
  have hP : ∀ z ∈ Subfield.closure D', ∀ e, W.Φ e z ∈ Subfield.closure D' := fun z hz e =>
    (Subfield.closure_le (t := (Subfield.closure D').comap (W.Φ e : W.N →+* W.N))).2
      (fun y hy => Subfield.subset_closure (hst y hy e)) hz
  have h1 := eventuallyCountableSubfield_forall (P := fun z (K₀ : Subfield W.K) => z ∈ adjoin K₀ (Set.range W.t ∪ W.S))
    ((countable_subfield_closure₂ D' hc).mono (Set.sep_subset _ fun z => ∀ e, W.Φ e z = z)) fun z hz => eventuallyCountableSubfield_mem_adjoin₂ _ z ((W.fix z).1 hz.2)
  have h2 := eventuallyCountableSubfield_forall (P := fun z (K₀ : Subfield W.K) => IsIntegral (Algebra.adjoin K₀ (Set.range W.t)) z)
    (hD.mono (Set.sep_subset _ fun z => z ∈ SurfaceActionLimitTower.M.CoordinateIntegralClosure W.K W.t)) fun z hz => eventuallyCountableSubfield_isIntegral _ z hz.2
  have h3 := eventuallyCountableSubfield_forall hc fun z _ => eventuallyCountableSubfield_isAlgebraic (K := W.K) (Set.range W.t) z (W.tb.isAlgebraic_field.isAlgebraic z)
  refine eventuallyCountableSubfield_mono (eventuallyCountableSubfield_and h1 (eventuallyCountableSubfield_and h2 h3)) ?_
  rintro K₀ ⟨h1, h2, h3⟩
  refine ⟨adjoin K₀ D', hsub.trans (subset_adjoin _ _), fun z hz hz' => h2 z ⟨hz, hz'⟩, fun z hz => ⟨fun e => ?_, ?_, fun h => ?_⟩⟩
  · exact (adjoin_le_iff (T := (adjoin K₀ D').comap ((W.Φ e).restrictScalars K₀ : W.N →ₐ[K₀] W.N))).2
      (fun y hy => subset_adjoin K₀ D' (hst y hy e)) hz
  · exact mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin K₀ (Set.range W.t)) W.N).restrictScalars K₀)).2
      (fun y hy => mem_algebraicClosure_iff.2 (h3 y hy)) hz)
  · refine mem_of_mem_span_of_fixed_by_averaging W.Φ hf (adjoin K₀ (Set.range W.t ∪ W.S)) (fun y hy => (W.fix y).2 ?_) _ hP (fun y hy hy' => h1 y ⟨hy, hy'⟩) z ?_ h
    · exact (adjoin_le_iff (T := (adjoin W.K (Set.range W.t ∪ W.S)).restrictScalars K₀)).2 (fun w hw => (mem_restrictScalars K₀).2 (subset_adjoin W.K _ hw)) hy
    · have a1 : z ∈ adjoin (adjoin K₀ (Set.range W.t ∪ W.S)) D' :=
        (adjoin_le_iff (T := (adjoin (adjoin K₀ (Set.range W.t ∪ W.S)) D').restrictScalars K₀)).2
          (fun w hw => (mem_restrictScalars K₀).2 (subset_adjoin (adjoin K₀ (Set.range W.t ∪ W.S)) D' hw)) hz
      have a2 : ∀ y ∈ D', IsAlgebraic (adjoin K₀ (Set.range W.t ∪ W.S)) y := fun y hy => by
        obtain ⟨f, hm, hf⟩ := (h3 y hy).isIntegral
        exact (isIntegral_of_monic_coeff_mem_range y f hm hf fun n => ⟨⟨_, adjoin.mono _ _ _ Set.subset_union_left (f.coeff n).2⟩, rfl⟩).isAlgebraic
      rw [← mem_toSubalgebra, adjoin_toSubalgebra_of_isAlgebraic a2, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at a1
      exact Submodule.span_mono ((Submonoid.closure_le (S := (Subfield.closure D').toSubmonoid)).2 Subfield.subset_closure) a1
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
