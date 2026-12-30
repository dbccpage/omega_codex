import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.CountableSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Countability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Averaging

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem x4_holds : ProPGrothendieck.MarkedSurfaceGroups.X4 := by
  classical
  rintro p _ Y E _ _ _ _ _ _ j κ W hj hi hκ ⟨F, _, _, fg, ⟨g⟩⟩ cl
  obtain ⟨D, hD, hA, hDe⟩ := oneFibre_CT_holds p Y E j κ W hj hi hκ
  choose c hc hN using fun z => oneFibre_SB_holds p Y E j κ W hj hi hκ {z} (Set.countable_singleton z)
  obtain ⟨K₁, k1, -, -, k2⟩ := exists_countable_relatively_closed_subfield (K := W.K) ∅ Set.countable_empty (Set.range fun i => W.x (tA W.K W.t i)) (Set.countable_range _)
  obtain ⟨M, m1, m2, m3, m4⟩ := OpenSubgroupCriterionFirstCase.x3_sub (fun z => algebraMap W.K W.N '' c z) (fun z => (hc z).image _) (algebraMap W.K W.N '' K₁ ∪ (D ∪ (Set.range W.t ∪ W.S)))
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
  exact ⟨W₀, N₀.val.toRingHom, m1.preimage_of_injOn (algebraMap W.K W.N).injective.injOn, ⟨F, _, _, fg, ⟨g.comp K₀.subtype⟩⟩, cl₀,
    fun z => ⟨fun m => (IsAlgebraic.algHom N₀.val m).tower_top W.K, fun e => hΦ e z⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
