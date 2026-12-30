import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
theorem cofinal_open_subgroups_property : aBS := by
  classical
  intro p _ k _ _ _ Q _ _ _ _ _ _ K _ _ _ ι T T' U U' J J' hF e e' h B1 B1'
  have hG := glu_holds₂ k (Qb p) Q
  obtain ⟨B, c, hB⟩ := exists_finsets_fixing_finset_constantExtension e B1
  obtain ⟨B', c', hB'⟩ := exists_finsets_fixing_finset_constantExtension e' B1'
  obtain ⟨c0, h0⟩ := h B B'
  obtain ⟨c1, h1⟩ := exists_finset_fixes_imp_fixes_intermediateField (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))
  refine ⟨c ∪ c' ∪ c0.image ι ∪ c1, fun σ hσ => ?_⟩
  obtain ⟨σ0, hs⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv fun x =>
    h1 σ (fun y hy => hσ y (by simp [hy])) _ (subset_adjoin _ _ ⟨x, rfl⟩)
  obtain ⟨τ, τ', κ, o, o', r⟩ := h0 σ0 fun x hx => ι.injective ((hs x).trans (hσ _ (by
    simp only [Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hx)))))
  obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift hG e σ0.toRingEquiv σ.toRingEquiv hs o
  obtain ⟨t', ot', ht'⟩ := exists_lift_constantExtension_of_lift hG e' σ0.toRingEquiv σ.toRingEquiv hs o'
  refine ⟨t, t', κ, ⟨ot.1, ot.2.1, hB t (fun z hz => by rw [ht, o.2.2 z hz]) fun x hx => ?_⟩,
    ⟨ot'.1, ot'.2.1, hB' t' (fun z hz => by rw [ht', o'.2.2 z hz]) fun x hx => ?_⟩, trivial⟩
  · rw [ot.1]; exact congrArg _ (hσ x (by simp [hx]))
  · rw [ot'.1]; exact congrArg _ (hσ x (by simp [hx]))
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_countable_cofinal_open_subgroups₂ (h : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) :
    ∃ C : Set (Subgroup Q), C.Countable ∧ (∀ N ∈ C, IsOpen (N : Set Q)) ∧
      ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ N ∈ C, N ≤ U := by
  classical
  obtain ⟨s, hs⟩ := h
  let S : ∀ n : ℕ, (s → Equiv.Perm (Fin n)) → Set (Subgroup Q) := fun n α =>
    {N | IsOpen (N : Set Q) ∧ ∃ t : Q →* Equiv.Perm (Fin n), (∀ i : s, t i = α i) ∧ N = t.ker}
  refine ⟨⋃ n, ⋃ α, S n α, ?_, ?_, fun U hU => ?_⟩
  · refine Set.countable_iUnion fun n => Set.countable_iUnion fun α => Set.Subsingleton.countable ?_
    rintro _ ⟨o, t, ht, rfl⟩ _ ⟨o', t', ht', rfl⟩
    have h1 : IsOpen (t.eqLocus t' : Set Q) := Subgroup.isOpen_mono (H₁ := t.ker ⊓ t'.ker)
      (fun d hd => (MonoidHom.mem_ker.1 hd.1).trans (MonoidHom.mem_ker.1 hd.2).symm) (o.inter o')
    have h2 := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le (t.eqLocus t')).2 fun d (hd : d ∈ (s : Set Q)) =>
      (ht ⟨d, hd⟩).trans (ht' ⟨d, hd⟩).symm) (Subgroup.isClosed_of_isOpen _ h1)
    rw [show t = t' from MonoidHom.ext fun d => h2 (hs ▸ Subgroup.mem_top d)]
  · intro N hN
    simp only [Set.mem_iUnion] at hN
    obtain ⟨_, _, hN⟩ := hN
    exact hN.1
  · have : Finite (Q ⧸ U) := U.quotient_finite_of_isOpen hU
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hN : IsOpen (U.normalCore : Set Q) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q ⧸ U)
    let u : Q →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ U))
    have hu : u.ker = U.normalCore := by
      rw [U.normalCore_eq_ker]
      ext d
      simp only [u, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact map_eq_one_iff _ e.permCongrHom.injective
    refine ⟨U.normalCore, ?_, U.normalCore_le⟩
    simp only [Set.mem_iUnion]
    exact ⟨n, fun i => u i, hN, u, fun _ => rfl, hu.symm⟩
variable [T2Space Q] [TotallyDisconnectedSpace Q] (hS : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤)
include hS
theorem exists_countable_descent_automorphism (T : BranchedGaloisCover k Q) : ∃ (x : T.KK) (A : Set k), A.Countable ∧
    ∀ (k0 : Subfield k) [IsAlgClosed k0], A ⊆ k0 → ∃ (T0 : BranchedGaloisCover k0 Q) (J : T0.KK →+* T.KK), T0.Ext k0.subtype T J ∧
    ∀ (τ : RingAut T.KK) (σ0 : k0 ≃+* k0), τ x = x → (∀ c : k0, τ (algebraMap k T.KK c) = algebraMap k T.KK (σ0 c)) →
      ∃ τ0 : RingAut T0.KK, ∀ z, J (τ0 z) = τ (J z) := by
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨x, hxf, hx, ha⟩ := (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).2.2 n hn
  have hxf' := (tower_mem_fixedField_top_iff T x).1 hxf
  obtain ⟨C, hC, hO, hU⟩ := exists_countable_cofinal_open_subgroups₂ hS
  have H : ∀ N : C, ∃ s : Finset T.KK, adjoin k (s : Set T.KK) = fx k T.af N.1 := fun N => by
    obtain ⟨m, hm⟩ := ((ga_holds₂ k Q T).2.1 N.1 (hO _ N.2)).1
    exact gal_fg hm
  choose s hs using H
  choose A hA hA' using fun z => exists_countable_isAlgebraic_adjoin_subfield x z (ha.isAlgebraic z)
  have := hC.to_subtype
  refine ⟨x, ⋃ N, ⋃ z : s N, A z, Set.countable_iUnion fun N => Set.countable_iUnion fun z => hA _, fun k0 _ h0 => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k0 T.KK, ∀ z, z ∈ E ↔ IsAlgebraic k0⟮x⟯ z :=
    ⟨(algebraicClosure k0⟮x⟯ T.KK).restrictScalars k0, fun z => mem_algebraicClosure_iff⟩
  have hk : ∀ τ : T.KK →+* T.KK, τ x = x → (∀ c, ∃ e, τ (algebraMap k0 _ c) = algebraMap k0 _ e) → ∀ z ∈ E, τ z ∈ E :=
    fun τ h1 h2 z hz => (hE _).2 (isAlgebraic_adjoin_map_of_fixed x τ h1 h2 z ((hE z).1 hz))
  have hst : ∀ d, ∀ z ∈ E, T.af d z ∈ E := fun d => hk (T.af d : T.KK →+* T.KK) (hxf' d) fun c => ⟨c, T.lin.1 d c⟩
  let x0 : E := ⟨x, (hE x).2 (isAlgebraic_algebraMap (⟨x, mem_adjoin_simple_self k0 x⟩ : k0⟮x⟯))⟩
  have ha0 : Algebra.IsAlgebraic k0⟮x0⟯ E := ⟨fun z => isAlgebraic_adjoin_of_algHom E.val x0 z ((hE z.1).1 z.2)⟩
  let J : E →+* T.KK := algebraMap E T.KK
  have hg : adjoin k (Set.range J) = ⊤ := eq_top_iff.2 fun z _ => by
    let U : Subgroup Q := (MulAction.stabilizer (RingAut T.KK) z).comap T.af
    obtain ⟨N, hN, hle⟩ := hU U (T.lin.2 z)
    have h1 : z ∈ adjoin k (s ⟨N, hN⟩ : Set T.KK) := (hs ⟨N, hN⟩).ge ((tower_mem_fixedField_iff T N z).2 fun d hd => hle hd)
    refine adjoin.mono k _ _ (fun w hw => ?_) h1
    refine ⟨⟨w, (hE w).2 (hA' w k0 fun c hc => h0 ?_)⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨N, hN⟩, Set.mem_iUnion.2 ⟨⟨w, hw⟩, hc⟩⟩
  have hJ : Cx k0.subtype J := constantExtensionLinearDisjoint_holds₂ k0 k k0.subtype E T.KK J x0 (fun _ => rfl) hg ha0 hx
  have hx0 : Transcendental k0 x0 := fun h => hx (h.ringHom_of_comp_eq k0.subtype J k0.subtype.injective rfl)
  obtain ⟨h1, h2, h3, h4⟩ := tower_of_stable_field_constantExtension k0.subtype T J hJ (gal_res T.af E hst) (fun _ _ => rfl) x0 hx0
    (fun d => Subtype.ext (hxf' d)) ha0
  refine ⟨{ KK := E, af := gal_res T.af E hst, lin := h1, inj := h2, curveCondition := h3, ram := h4 }, J, ⟨hJ.cst, fun _ _ => rfl, hg⟩,
    fun τ σ0 e1 e2 => ?_⟩
  have k1 := hk (τ : T.KK →+* T.KK) e1 fun c => ⟨σ0 c, e2 c⟩
  have k2 := hk (τ.symm : T.KK →+* T.KK) (τ.symm_apply_eq.2 e1.symm) fun c => ⟨σ0.symm c, τ.symm_apply_eq.2 (by
    have := e2 (σ0.symm c)
    rw [σ0.apply_symm_apply] at this
    exact this.symm)⟩
  exact ⟨{ toFun := fun z => ⟨τ z.1, k1 z.1 z.2⟩
           invFun := fun z => ⟨τ.symm z.1, k2 z.1 z.2⟩
           left_inv := fun z => Subtype.ext (τ.symm_apply_apply z.1)
           right_inv := fun z => Subtype.ext (τ.apply_symm_apply z.1)
           map_mul' := fun y z => Subtype.ext (map_mul τ y.1 z.1)
           map_add' := fun y z => Subtype.ext (map_add τ y.1 z.1) }, fun _ => rfl⟩
theorem exists_tower_descent_countable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (T T' : BranchedGaloisCover k Q) (R)
    (hT : T.SmallAutomorphismsLiftToTowers p T' K R) : ∃ (K0 k0 : Type) (_ : Field K0) (_ : Field k0) (_ : CharZero k0)
    (_ : IsAlgClosed k0) (_ : Algebra K0 k0) (_ : Algebra.IsAlgebraic K0 k0) (_ : Countable K0) (_ : K0 →+* K) (ι : k0 →+* k)
    (T0 T0' : BranchedGaloisCover k0 Q) (J : T0.KK →+* T.KK) (J' : T0'.KK →+* T'.KK), T0.Ext ι T J ∧ T0'.Ext ι T' J' ∧ T0.SmallAutomorphismsLiftToTowers p T0' K0 R := by
  classical
  obtain ⟨x, A, hA, H⟩ := exists_countable_descent_automorphism hS T
  obtain ⟨x', A', hA', H'⟩ := exists_countable_descent_automorphism hS T'
  obtain ⟨K0, k0, _, _, h1, h2, h3, h4⟩ := countableConstantsDescent_holds p k K (A ∪ A') (hA.union hA')
  obtain ⟨T0, J, hJ, hτ⟩ := H k0 (Set.subset_union_left.trans h3)
  obtain ⟨T0', J', hJ', hτ'⟩ := H' k0 (Set.subset_union_right.trans h3)
  refine ⟨K0, k0, _, _, _, _, _, h1, h2, K0.subtype, k0.subtype, T0, T0', J, J', hJ, hJ', fun B B' => ?_⟩
  obtain ⟨c, hc⟩ := hT (insert x (B.image J)) (insert x' (B'.image J'))
  obtain ⟨c0, hc0⟩ := h4 c
  refine ⟨c0, fun σ0 h0 => ?_⟩
  obtain ⟨σ, hσ, hσ0⟩ := hc0 σ0 h0
  obtain ⟨τ, τ', κ, o, o', hR⟩ := hc σ hσ
  have key : ∀ (U : BranchedGaloisCover k Q) (U0 : BranchedGaloisCover k0 Q) (I : U0.KK →+* U.KK) (y : U.KK) (D : Finset U0.KK) (t : RingAut U.KK),
      U0.Ext k0.subtype U I → U.LiesOverWithActionFixing σ t κ (insert y (D.image I)) → ∀ t0 : RingAut U0.KK, (∀ z, I (t0 z) = t (I z)) →
      U0.LiesOverWithActionFixing σ0 t0 κ D := fun U U0 I y D t hI ho t0 h => by
    refine ⟨fun e => I.injective ?_, fun d z => I.injective ?_, fun z hz => I.injective ?_⟩
    · rw [h, hI.cst, hI.cst, ho.1]; exact congrArg _ (hσ0 e)
    · rw [h, hI.eqv, hI.eqv, ho.2.1, h]
    · rw [h]; exact ho.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
  obtain ⟨τ0, e0⟩ := hτ τ σ0.toRingEquiv (o.2.2 _ (Finset.mem_insert_self _ _)) fun e => by rw [o.1, hσ0]; rfl
  obtain ⟨τ0', e0'⟩ := hτ' τ' σ0.toRingEquiv (o'.2.2 _ (Finset.mem_insert_self _ _)) fun e => by rw [o'.1, hσ0]; rfl
  refine ⟨τ0, τ0', κ, key T T0 J x B τ hJ o τ0 e0, key T' T0' J' x' B' τ' hJ' o' τ0' e0', ?_⟩
  rw [← CurvesBelowTowersStatements.chi_eq p k0.subtype σ0.toRingEquiv σ.toRingEquiv fun e => (hσ0 e).symm]
  exact hR
end
theorem closedFieldGroupSecondProperty_holds : closedFieldGroupSecondProperty := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ K _ _ _ hK hs T T' h
  obtain ⟨K0, k0, _, _, _, _, _, _, hc, j, ι, T0, T0', J, J', e, e', h0⟩ := exists_tower_descent_countable hs p K T T' _ h
  obtain ⟨ι0, hf⟩ := (emb p k0 K0 (subPadic_of_ringHom p j hK)).2 hc
  obtain ⟨U, I, f⟩ := bcx_holds k0 (Qb p) Q ι0 T0
  obtain ⟨U', I', f'⟩ := bcx_holds k0 (Qb p) Q ι0 T0'
  exact ⟨k0, _, _, _, ι, ι0, T0, T0', U, U', ⟨J, e⟩, ⟨J', e'⟩, ⟨I, f⟩, ⟨I', f'⟩, cofinal_open_subgroups_property p k0 Q K0 ι0 T0 T0' U U' I I' hf f f' h0⟩
end ProPGrothendieck.MetabelianQuotients
