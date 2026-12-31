import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Part01

noncomputable section
namespace ProPGrothendieck.SO
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase
theorem exists_countable_base_model : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y E _ _ j κ W => IsSubPadic p W.K → IsAlgClosed W.N → ∃ (W₀ : Ba Y E j κ) (f : W₀.N →+* W.N), W₀.d = W.d ∧ Countable W₀.K ∧ IsSubPadic p W₀.K ∧ IsAlgClosed W₀.N ∧
    ∀ z, (IsAlgebraic W₀.K z → IsAlgebraic W.K (f z)) ∧ ∀ e, f (W₀.Φ e z) = W.Φ e (f z) := by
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
  exact ⟨W₀, N₀.val.toRingHom, rfl, m1.preimage_of_injOn (algebraMap W.K W.N).injective.injOn, ⟨F, _, _, fg, ⟨g.comp K₀.subtype⟩⟩, cl₀,
    fun z => ⟨fun m => (IsAlgebraic.algHom N₀.val m).tower_top W.K, fun e => hΦ e z⟩⟩
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G G' : Subgroup (MulAut Y.Q)}
theorem so_le (s : IsVirtuallySolubleOnLayers G) (h : G' ≤ G) : IsVirtuallySolubleOnLayers G' := fun O c => by
  obtain ⟨P, d, a, b⟩ := s O c
  refine ⟨P.comap (Subgroup.inclusion h), d, fun z => a ?_, fun e m => b _ (map_derivedSeries_le_derivedSeries ((Subgroup.inclusion h).subgroupComap P) d ⟨e, m, rfl⟩)⟩
  rw [Subgroup.index_comap] at z
  exact Subgroup.index_eq_zero_of_relIndex_eq_zero z
theorem isInfiniteNodeFree_of_relIndex_ne_zero (m : IsInfiniteNodeFree G) (c : IsCompactOverInner G') (i : G'.relIndex G ≠ 0) (f : ∀ k ∈ G', ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) : IsInfiniteNodeFree G' :=
  ⟨c, by_contra fun z => Subgroup.relIndex_ne_zero_trans z i m.2.1, f, fun x h => m.2.2.2 x ⟨h.1, fun O n a b => by
    obtain ⟨P, -, u, v⟩ := h.2 O n a b
    exact ⟨P ⊓ G, inf_le_right, by rw [Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_ne_zero_trans u i, fun k w => v k w.1⟩⟩⟩
theorem multiplier_unique_of_form_scaling {k : MulAut Y.Q} {u} (h : HasMultiplier₂ k u) {v : ℤ_[p]} (e : ∀ l l' : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (k ∘ Y.a) (k ∘ Y.b) l l' = v * om p Y.a Y.b l l') : (u : ℤ_[p]) = v := by
  obtain ⟨l, l', x, y, z⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  simpa [z] using (h.2 l l' x y).symm.trans (e l l' x y)
theorem compactness_condition_map {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (a : Continuous j) (b : Function.Injective j) (c : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    {D : Subgroup E} (d : IsClosed (D : Set E)) (m : ∀ q, j q ∈ D) : IsCompactOverInner (D.map κ) :=
  ⟨by rintro _ ⟨q, rfl⟩; exact ⟨j q, m q, MulEquiv.ext fun u => b (by rw [c]; simp)⟩, D, _, _, inferInstance, isCompact_iff_compactSpace.1 d.isCompact, κ.comp D.subtype,
    (continuous_action_of_conj_embedding a b c).comp (continuous_subtype_val.prodMap continuous_id), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩
theorem not_mo_of_so_range (lc : LC) : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ κ W => IsSubPadic p W.K → IsAlgClosed W.N → W.d = 1 → (∀ e, AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (cyclotomicCharacter W.N p (W.Φ e).toRingEquiv : ℤ_[p]ˣ)) → IsVirtuallySolubleOnLayers κ.range →
    ∀ G, (∀ k ∈ G, ∃ e, κ e = k ∧ ∀ z, IsAlgebraic W.K z → W.Φ e z = z) → ¬ IsInfiniteNodeFree G := by
  intro p _ Y E _ _ _ _ _ _ j κ W a b c sp cl d1 h2 so Γ hΓ mo
  obtain ⟨W₀, f, d0, cn, s₀, cl₀, hf⟩ := exists_countable_base_model p Y E j κ W a b c sp cl
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W₀ a b c ι hι
  have : CharZero W.K := (algebraMap W.K W.k).charZero
  have : CharZero W.N := charZero_of_injective_algebraMap (algebraMap W.K W.N).injective
  have : CharZero W₀.N := f.charZero
  obtain ⟨ch, G, H, mG, -, -, le, ix, hH⟩ := MarkedSurfaceGroups.by_idx p Y E j κ W₀ a b c ι Z V i₀ y h cl₀
  have z2 : ∀ e, Z.H2 e := fun e => by
    obtain ⟨u, u1, u2⟩ := ch e
    unfold Ac.H2
    rw [u1, u2]; exact CurvesBelowTowersStatements.chi_eq p f (W₀.Φ u).toRingEquiv (W.Φ u).toRingEquiv (fun z => (hf z).2 u) ▸ h2 u
  refine lc p Y Z V ?_ z2 (so_le so (by rintro _ ⟨e, rfl⟩; exact (ch e).imp fun _ u => u.1.symm)) (isInfiniteNodeFree_of_relIndex_ne_zero mo (compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) (isClosed_singleton.preimage Z.con.2.2) fun q => (Z.inn 1 q).2)
    (fun z => ix ?_) ?_)
  · have := congrArg Set.ncard h.2.1
    rwa [Set.ncard_image_of_injective _ i₀.injective, Set.ncard_range_of_injective V.tb.1.injective, Set.ncard_range_of_injective W₀.tb.1.injective, Nat.card_fin, Nat.card_fin, d0, d1] at this
  · have z := Subgroup.relIndex_eq_zero_of_le_right (L := G.map κ) (fun k m => (hΓ k m).imp fun e o => ⟨(mG e).2 fun z m => f.injective (((hf z).2 e).trans (o.2 _ ((hf z).1 m))), o.1⟩) z
    rw [← Subgroup.relIndex_comap] at z
    exact Subgroup.relIndex_eq_zero_of_le_left (fun e o => by exact hH e o) z
  · rintro _ ⟨e, o, rfl⟩ u t
    rw [show u = 1 from Units.ext ((multiplier_unique_of_form_scaling t ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (z2 e))).trans (by rw [show Z.pr e = 1 from o, map_one]))]
    exact .one
def NoSolubleActionWithoutNode (C : Cardinal → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (o : p ≠ 2), IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g (a b : Fin g → Q) hs hp
  (κ : E →* MulAut Q) G, (∀ e q, j (κ e q) = e * j q * e⁻¹) → C (Algebra.trdeg K F) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b → IsVirtuallySolubleOnLayers (Y := ⟨Q, g, a, b, o, hp, hs⟩) κ.range → G ≤ ((Ge F).comap π).map κ → ¬ IsInfiniteNodeFree (Y := ⟨Q, g, a, b, o, hp, hs⟩) G
theorem noSolubleActionWithoutNode_one (lc : LC) : NoSolubleActionWithoutNode (· = 1) := by
  rintro p _ K _ _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu _ _ _ g a b hs hpro κ G hκ d1 hc so le
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  let Y : ClosedProPSurfaceGroup p := ⟨Q, g, a, b, hp, hpro, hs⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  obtain ⟨d, t, x, c, n1, n2, n3, -⟩ := oneFibre_NO_holds K Ω A m hm
  let Φ : E →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E j κ :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := x, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h e)
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π (j q) z = z
        rw [MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π e) h2
        obtain ⟨q, hq⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h3])
        obtain rfl : e = j q * e' := by rw [hq, inv_mul_cancel_right]
        refine ⟨q, MulEquiv.ext fun u => hi ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  refine not_mo_of_so_range lc p Y E j κ W hj hi hκ hK (inferInstance : IsAlgClosed Ω) ?_ (fun e => (h2_action_iff_forall_om_comp_eq_mul a b (κ e) _).2 (hc e _ (hκ e))) so G fun k m => (le m).imp fun e o => ⟨o.2, (mem_Ge_iff_fixes_algebraic _ _).1 o.1⟩
  have := n1.cardinalMk_eq_trdeg
  rw [← trdeg_add_eq K (adjoin K (A : Set Ω)) (A := Ω), trdeg_eq_zero (R := adjoin K (A : Set Ω)) (A := Ω), add_zero, d1] at this
  simpa using this
end ProPGrothendieck.SO
