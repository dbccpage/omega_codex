import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.StableSubfield

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem x3_cl {X : Type} (g : Set X → Set X) (hg : ∀ s, s.Finite → (g s).Countable) (c : Set X) (hc : c.Countable) : ∃ M : Set X, M.Countable ∧ c ⊆ M ∧ ∀ s, s.Finite → s ⊆ M → g s ⊆ M := by
  let M : ℕ → Set X := fun n => n.rec c fun _ A => A ∪ ⋃ s ∈ {s | s.Finite ∧ s ⊆ A}, g s
  have m : Monotone M := monotone_nat_of_le_succ fun n => Set.subset_union_left
  refine ⟨⋃ n, M n, Set.countable_iUnion fun n => n.rec hc fun _ h => h.union ((Set.countable_ofPred_finite_subset h).biUnion fun s a => hg s a.1), Set.subset_iUnion M 0, fun s f h => ?_⟩
  obtain ⟨n, hn⟩ := m.directed_le.exists_mem_subset_of_finset_subset_biUnion (s := f.toFinset) (by simpa using h)
  exact Set.subset_iUnion_of_subset (n + 1) (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem (u := g) (s := {s | s.Finite ∧ s ⊆ M n}) ⟨f, by simpa using hn⟩) _)
theorem x3_sub {N : Type} [Field N] (g : N → Set N) (hg : ∀ z, (g z).Countable) (c : Set N) (hc : c.Countable) :
    ∃ M : Subfield N, (M : Set N).Countable ∧ c ⊆ M ∧ (∀ z ∈ M, g z ⊆ M) ∧ ∀ z, IsAlgebraic M z → z ∈ M := by
  obtain ⟨M, a, b, h⟩ := x3_cl (fun s => algebraicClosure (Subfield.closure s) N ∪ ⋃ z ∈ s, g z) (fun s f => Set.Countable.union (Cardinal.le_aleph0_iff_set_countable.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max (Subfield.closure s) (algebraicClosure (Subfield.closure s) N)).trans (max_le ((Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.2 f.countable) le_rfl)) le_rfl))) (f.countable.biUnion fun z _ => hg z)) c hc
  have k : ∀ s : Set N, s.Finite → s ⊆ M → ∀ z ∈ Subfield.closure s, z ∈ M := fun s f m z n => h s f m (.inl ((algebraicClosure (Subfield.closure s) N).algebraMap_mem ⟨z, n⟩))
  have k2 : ∀ {x y}, x ∈ M → y ∈ M → ∀ z ∈ Subfield.closure {x, y}, z ∈ M := fun m n => k _ (Set.toFinite _) (Set.pair_subset m n)
  have l : ∀ x y : N, x ∈ Subfield.closure {x, y} := fun x y => Subfield.subset_closure (.inl rfl)
  have r : ∀ x y : N, y ∈ Subfield.closure {x, y} := fun x y => Subfield.subset_closure (.inr rfl)
  refine ⟨{ carrier := M
            mul_mem' := fun m n => k2 m n _ (mul_mem (l _ _) (r _ _))
            one_mem' := k ∅ Set.finite_empty (Set.empty_subset _) _ (one_mem _)
            add_mem' := fun m n => k2 m n _ (add_mem (l _ _) (r _ _))
            zero_mem' := k ∅ Set.finite_empty (Set.empty_subset _) _ (zero_mem _)
            neg_mem' := fun m => k2 m m _ (neg_mem (l _ _))
            inv_mem' := fun _ m => k2 m m _ (inv_mem (l _ _)) }, a, b, fun z m => (Set.subset_union_of_subset_right (by simp) _).trans (h {z} (Set.toFinite _) (Set.singleton_subset_iff.2 m)), ?_⟩
  rintro z ⟨P, n, e⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (Subfield.closure (Set.range (P.map (algebraMap _ N)).coeff)) N) (P.map (algebraMap _ N))).2
    fun i => ⟨⟨_, Subfield.subset_closure ⟨i, rfl⟩⟩, rfl⟩)
  refine h _ (Polynomial.finite_range_coeff _) (by rintro _ ⟨i, rfl⟩; rw [Polynomial.coeff_map]; exact (P.coeff i).2) (.inl (mem_algebraicClosure_iff.2 ⟨q, ?_, ?_⟩))
  · rintro rfl
    exact Polynomial.map_ne_zero n (hq.symm.trans (Polynomial.map_zero _))
  · rw [← Polynomial.aeval_map_algebraMap N, hq, Polynomial.aeval_map_algebraMap, e]
theorem openImage_X3 : OpenSubgroupCriterionThirdCase.CountableDetectingSet → OpenSubgroupCriterionThirdCase.SubfieldOverSmallConstants → X3 := by
  classical
  rintro ct sb p _ Y E _ _ _ _ _ _ j κ W hj hi hκ ⟨F, _, _, fg, ⟨g⟩⟩ ⟨cl, h2, n, og⟩
  obtain ⟨D, hD, hA, hDe⟩ := ct p Y E j κ W hj hi hκ
  choose c hc hN using fun z => sb p Y E j κ W hj hi hκ {z} (Set.countable_singleton z)
  obtain ⟨K₁, k1, -, -, k2⟩ := exists_countable_relatively_closed_subfield (K := W.K) ∅ Set.countable_empty (Set.range fun i => W.x (tA W.K W.t i)) (Set.countable_range _)
  obtain ⟨M, m1, m2, m3, m4⟩ := x3_sub (fun z => algebraMap W.K W.N '' c z) (fun z => (hc z).image _) (algebraMap W.K W.N '' K₁ ∪ (D ∪ (Set.range W.t ∪ W.S)))
    ((Set.Countable.image k1 _).union (hD.union ((Set.countable_range _).union W.S.countable_toSet)))
  let K₀ := M.comap (algebraMap W.K W.N)
  let N₀ : IntermediateField K₀ W.N := M.toIntermediateField fun a => a.2
  have hDN : D ∪ (Set.range W.t ∪ W.S) ⊆ N₀ := Set.subset_union_right.trans m2
  have key : ∀ z ∈ N₀, (z ∈ CoordinateIntegralClosure W.K W.t → z ∈ CoordinateIntegralClosure K₀ W.t) ∧ (∀ e, W.Φ e z ∈ N₀) ∧ IsAlgebraic (adjoin K₀ (Set.range W.t)) z ∧ ((∀ e, W.Φ e z = z) → z ∈ adjoin K₀ (Set.range W.t ∪ W.S)) := fun z m => by
    obtain ⟨L, a, b, d⟩ := hN z K₀ fun y h => m3 z m ⟨y, h, rfl⟩
    have := d z (a (.inl rfl))
    exact ⟨b z rfl, fun e => m4 _ ((d _ (this.1 e)).2.1.tower_top_of_subalgebra_le (A := (adjoin K₀ (Set.range W.t)).toSubalgebra) (B := N₀.toSubalgebra)
      (adjoin_le_iff.2 fun y h => hDN (.inr (.inl h)))), this.2⟩
  have : CharZero W.K := (algebraMap W.K W.k).charZero
  have : CharZero W.N := charZero_of_injective_algebraMap (algebraMap W.K W.N).injective
  have : IsAlgClosure K₀ (algebraicClosure K₀ W.k) := algebraicClosure.isAlgClosure K₀ W.k
  have hk : IsAlgClosed (algebraicClosure K₀ W.k) := IsAlgClosure.isAlgClosed K₀
  have cl₀ : IsAlgClosed N₀ := .of_exists_root _ fun P _ ir => by
    obtain ⟨z, e⟩ := IsAlgClosed.exists_aeval_eq_zero W.N P (Polynomial.degree_pos_of_irreducible ir).ne'
    exact ⟨⟨z, m4 z ⟨P, ir.ne_zero, e⟩⟩, (algebraMap N₀ W.N).injective ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ P).symm.trans (e.trans (map_zero _).symm))⟩
  let t₀ : Fin W.d → N₀ := fun i => ⟨W.t i, hDN (.inr (.inl ⟨i, rfl⟩))⟩
  let S₀ : Finset N₀ := W.S.preimage (↑) Subtype.val_injective.injOn
  have eS : N₀.val '' (Set.range t₀ ∪ S₀) = Set.range W.t ∪ W.S := by
    rw [Set.image_union, ← Set.range_comp, Finset.coe_preimage]
    exact congrArg _ (Set.image_preimage_eq_of_subset fun z h => ⟨⟨z, hDN (.inr (.inr h))⟩, rfl⟩)
  have eA : ∀ z : N₀, z ∈ adjoin K₀ (Set.range t₀ ∪ S₀) ↔ z.1 ∈ adjoin K₀ (Set.range W.t ∪ W.S) := fun z => by
    rw [← eS, ← adjoin_map]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, h, e⟩ => (Subtype.ext e : y = z) ▸ h⟩
  let Φ₀ := restrictActionToSubfield W.Φ N₀ fun z hz => (key z hz).2.1
  have hΦ : ∀ e z, (Φ₀ e z : W.N) = W.Φ e z := fun _ _ => rfl
  let u : CoordinateIntegralClosure K₀ t₀ →+* CoordinateIntegralClosure W.K W.t := (N₀.val.toRingHom.comp (CoordinateIntegralClosure K₀ t₀).val.toRingHom).codRestrict (CoordinateIntegralClosure W.K W.t) fun z =>
    map_mem_integralElements_of_eq (t := t₀) (t' := W.t) K₀.subtype N₀.val.toRingHom (fun _ => rfl) (fun _ => rfl) z.2
  let φ : CoordinateIntegralClosure K₀ t₀ →ₐ[K₀] W.k := { W.x.toRingHom.comp u with commutes' := fun a => W.x.commutes a.1 }
  have hφ : ∀ z, φ z ∈ algebraicClosure K₀ W.k := algHom_mem_algebraicClosure_of_generators φ fun i => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (k2 _ ⟨i, rfl⟩)).ringHom_of_comp_eq
    (Subfield.inclusion (T := K₀) fun y h => m2 (.inl ⟨y, h, rfl⟩)) (RingHom.id _) (RingHom.injective _) rfl)
  have ht : ∀ e i, W.Φ e (W.t i) = W.t i := fun e i => (W.fix _).2 (subset_adjoin _ _ (.inl ⟨i, rfl⟩)) e
  let W₀ : Ba Y E j κ :=
    { K := K₀, k := algebraicClosure K₀ W.k, N := N₀, Φ := Φ₀, d := W.d, t := t₀, S := S₀
      x := φ.codRestrict (algebraicClosure K₀ W.k).toSubalgebra hφ
      tb := isTranscendenceBasis_of_comp_algebraicIndependent N₀.val (W.tb.1.restrictScalars Subtype.val_injective) fun z => (key z z.2).2.2.1
      fix := fun z => by
        rw [eA]
        refine ⟨fun h => (key z z.2).2.2.2 fun e => congrArg Subtype.val (h e), fun h e => Subtype.ext ((W.fix _).2 ?_ e)⟩
        exact (adjoin_le_iff (T := (adjoin W.K (Set.range W.t ∪ W.S)).restrictScalars K₀)).2 (subset_adjoin W.K _) h
      opn := fun z => by simpa only [Subtype.ext_iff, hΦ] using W.opn z.1
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => Subtype.ext (by rw [hΦ, W.trivialOnSurfaceGroup]; rfl)
      un := fun m hm e he => (hDe e).resolve_right fun ⟨n, a, y, hay, hs⟩ => hm (ideal_eq_top_of_sum_mul_sub_eq_one N₀.val t₀ (Φ₀ e) (W.Φ e) (hΦ e)
        (fun i => Subtype.ext (ht e i)) D (fun z hz => ⟨⟨⟨z, hDN (.inl hz)⟩, rfl⟩, (key z (hDN (.inl hz))).1 (hA z hz)⟩) a y hay hs m he) }
  refine ⟨W₀, N₀.val.toRingHom, m1.preimage_of_injOn (algebraMap W.K W.N).injective.injOn, ⟨F, _, _, fg, ⟨g.comp K₀.subtype⟩⟩, ⟨cl₀, fun e => ?_, n, fun a b u v => ?_⟩, hΦ⟩
  · exact CurvesBelowTowersStatements.chi_eq p N₀.val.toRingHom (Φ₀ e).toRingEquiv (W.Φ e).toRingEquiv (hΦ e) ▸ h2 e
  · exact (og a b u v).imp fun e h => ⟨fun z m => Subtype.ext (h.1 z.1 ((IsAlgebraic.algHom N₀.val m).tower_top W.K)), h.2⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
