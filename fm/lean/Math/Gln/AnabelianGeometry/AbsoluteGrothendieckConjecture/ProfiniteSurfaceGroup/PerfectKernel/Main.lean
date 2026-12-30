import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.QuotientMarking
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PerfectKernel₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem exists_pGroup_hom_ne_one_of_isSolvable (R : Type) [Group R] [Finite R] [Group.IsSolvable R] [Nontrivial R] :
    ∃ (l : ℕ) (_ : Fact l.Prime) (Q : Type) (_ : Group Q) (_ : Finite Q) (s : R →* Q), IsPGroup l Q ∧ ∃ r : R, s r ≠ 1 := by
  have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial R
  have : Nontrivial (Abelianization R) := QuotientGroup.nontrivial_iff.2 h1.ne
  have : Finite (Abelianization R) := inferInstanceAs (Finite (R ⧸ commutator R))
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := Abelianization R)).ne'
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' l hd
  let w : Abelianization R →* Abelianization R := powMonoidHom l
  have h2 : ¬ Function.Surjective w := fun h => by
    have h3 : a = 1 := (Finite.injective_iff_surjective.2 h) (by
      change a ^ l = 1 ^ l
      rw [← ha, pow_orderOf_eq_one, one_pow])
    rw [h3, orderOf_one] at ha
    exact hl.one_lt.ne ha
  obtain ⟨b, hb⟩ := not_forall.1 h2
  obtain ⟨r, rfl⟩ : ∃ r : R, Abelianization.of r = b := QuotientGroup.mk_surjective b
  refine ⟨l, this, Abelianization R ⧸ w.range, inferInstance, inferInstance,
    (QuotientGroup.mk' _).comp Abelianization.of, fun g => ⟨1, ?_⟩, r, fun h => hb ((QuotientGroup.eq_one_iff _).1 h)⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨g, rfl⟩

theorem exists_open_subgroup_contains_inertia_disjoint {k : Type} [Field k] {M : Type} [Field M] [CharZero M] [Algebra k M] (S : Finset (Place k M))
    {C : Set (GaM M)} (hC : IsCompact C) (h : ∀ γ ∈ C, ¬ InAll S γ) : ∃ N : Subgroup (GaM M), N.Normal ∧
      IsOpen (N : Set (GaM M)) ∧ (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
        CurveSurfaceGroup.Ine V O δ → δ ∈ N) ∧ ∀ γ ∈ C, γ ∉ N := by
  let I := {N : Subgroup (GaM M) // N.Normal ∧ IsOpen (N : Set (GaM M)) ∧
    ∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N}
  have : Nonempty I := ⟨⊤, inferInstance, isOpen_univ, fun _ _ _ _ _ => trivial⟩
  obtain ⟨N, hN⟩ := hC.elim_directed_family_closed (fun N : I => (N.1 : Set (GaM M)))
    (fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1)
    (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      exact fun γ hγ => h γ hγ.1 fun N a b c => Set.mem_iInter.1 hγ.2 ⟨N, a, b, c⟩)
    (fun N N' => ⟨⟨N.1 ⊓ N'.1, by have := N.2.1; have := N'.2.1; infer_instance, N.2.2.1.inter N'.2.2.1,
      fun V O δ h1 h2 => ⟨N.2.2.2 V O δ h1 h2, N'.2.2.2 V O δ h1 h2⟩⟩, fun _ h => h.1, fun _ h => h.2⟩)
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem] at hN
  exact ⟨N.1, N.2.1, N.2.2.1, N.2.2.2, fun γ h1 h2 => hN γ ⟨h1, h2⟩⟩

theorem exists_open_isLocallyConstant_extension_trivial_on {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K N : Subgroup G) [N.Normal]
    (hN : IsOpen (N : Set G)) {P : Type} [Group P] (t : K →* P) (h : ∀ γ : K, (γ : G) ∈ N → t γ = 1) :
    ∃ (V : Subgroup G) (T : V →* P), IsOpen (V : Set G) ∧ K ≤ V ∧ IsLocallyConstant T ∧
      (∀ (v : V) (γ : K), (v : G) = γ → T v = t γ) ∧ ∀ v : V, (v : G) ∈ N → T v = 1 := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  let T0 : φ.range →* P := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨t, fun γ hγ =>
    h γ ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hγ))⟩
  have hT : ∀ γ : K, T0 (φ.rangeRestrict γ) = t γ := fun γ => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ γ
  let V : Subgroup G := φ.range.comap (QuotientGroup.mk' N)
  let r : V →* φ.range := ((QuotientGroup.mk' N).comp V.subtype).codRestrict _ fun v => v.2
  have hr : Continuous r := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  refine ⟨V, T0.comp r, (isOpen_discrete (φ.range : Set (G ⧸ N))).preimage QuotientGroup.continuous_mk,
    fun γ hγ => ⟨⟨γ, hγ⟩, rfl⟩, (IsLocallyConstant.of_discrete T0).comp_continuous hr, fun v γ hv => ?_, fun v hv => ?_⟩
  · rw [← hT]
    exact congrArg T0 (Subtype.ext (congrArg (QuotientGroup.mk' N) hv))
  · rw [MonoidHom.comp_apply, show r v = 1 from Subtype.ext ((QuotientGroup.eq_one_iff _).2 hv), map_one]

theorem perfectness_main (hUp : Up_Cut) (hR : Rank_Cut) (hO : Orb_Cut) (hG : Gal_Cut) (hH : RiemannHurwitzOpenSubgroup)
    (hGen : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
      [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M],
      QuotientBoundByGenus l k M) : PerfectnessStatement := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ S ρ m e hS hc hs hin he hm1 hm P0 _ _ _ t0 ht0 hk0
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  by_contra hne
  obtain ⟨γ0, hγ0⟩ := not_forall.1 hne
  have : Nontrivial t0.range := ⟨⟨t0.rangeRestrict γ0, 1, fun h => hγ0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨l, _, P, _, _, s, hP, ⟨_, γ, rfl⟩, hγ⟩ := exists_pGroup_hom_ne_one_of_isSolvable t0.range
  let t : ρ.ker →* P := s.comp t0.rangeRestrict
  have ht : IsLocallyConstant t := IsLocallyConstant.comp (f := t0.rangeRestrict)
    (ht0.desc _ Subtype.val Subtype.val_injective) s
  have hKc : IsClosed (ρ.ker : Set (GaM M)) := isClosed_singleton.preimage hc
  have : CompactSpace ρ.ker := isCompact_iff_compactSpace.1 hKc.isCompact
  obtain ⟨N, _, n2, n3, n4⟩ := exists_open_subgroup_contains_inertia_disjoint S (C := Subtype.val '' {δ : ρ.ker | t δ = 1}ᶜ)
    ((ht.isOpen_fiber 1).isClosed_compl.isCompact.image continuous_subtype_val) (by
      rintro _ ⟨δ, hδ, rfl⟩ h
      exact hδ (show s _ = 1 by rw [show t0.rangeRestrict δ = 1 from Subtype.ext (hk0 δ h), map_one]))
  obtain ⟨V, T, v1, v2, v3, v4, v5⟩ := exists_open_isLocallyConstant_extension_trivial_on ρ.ker N n2 t fun δ hδ => by_contra fun h => n4 _ ⟨δ, h, rfl⟩ hδ
  have hVU : (V.map ρ).comap ρ = V := Subgroup.comap_map_eq_self v2
  have hU : IsOpen (V.map ρ : Set F) := (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by
    rw [← Subgroup.coe_comap, hVU]
    exact v1)
  have hidx : V.index = (V.map ρ).index := by rw [← Subgroup.index_comap_of_surjective _ hs, hVU]
  let af : GaM M →* RingAut (AlgebraicClosure M) := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have hL : Lin k af := ⟨fun f c => f.commutes (algebraMap k M c), fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : Fix af j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  have hI : ∀ (V0 : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V0 ∉ S → CurveSurfaceGroup.Ine V0 O δ →
      ρ δ = 1 := fun V0 O δ a b => hin δ fun N _ _ h => h V0 O δ a b
  obtain ⟨M', _, _, _, _, _, j', i, S', r1, r2, r3, r4⟩ := hH k M (GaM M) _ af j V ρ.ker S hL hF v1 inferInstance v2
    (fun f hf => by rw [show f = 1 from AlgEquiv.ext fun z => DFunLike.congr_fun hf z]; exact one_mem _)
    fun O V0 a b f hf => hI V0 O.1 f b ⟨a, hf⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen v1).isCompact
  have hL' : Lin k (af.comp V.subtype) := ⟨fun f => hL.1 f, fun z => (hL.2 z).preimage continuous_subtype_val⟩
  obtain ⟨ι, r, g1, g2, g3, g4, -, g6, -⟩ := hG k M' V V _ _ j' (MonoidHom.id V) hL' r1 continuous_id
    Function.surjective_id fun f hf => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun hf z)
  have hr : ∀ (δ : GaM M') (z : AlgebraicClosure M), ι ((r δ : GaM M) z) = δ (ι z) := fun δ z => by
    obtain ⟨f, hf⟩ := g4 δ
    rw [g6 δ f hf]
    exact hf z
  have ine : ∀ (V' : Place k M') (O : ValuationSubring (AlgebraicClosure M')), V' ∉ S' →
      O.comap (algebraMap M' (AlgebraicClosure M')) = V'.1 → ∀ δ : GaM M', (∀ z, z ∈ O ↔ δ z ∈ O) →
      ∃ (V0 : Place k M) (O0 : ValuationSubring (AlgebraicClosure M)), V0 ∉ S ∧ CurveSurfaceGroup.Ine V0 O0 (r δ : GaM M) := by
    intro V' O a b δ c
    have e1 : ∀ m' : M', j' m' ∈ O.comap ι ↔ m' ∈ V'.1 := fun m' => by
      rw [ValuationSubring.mem_comap, g3, ← b, ValuationSubring.mem_comap]
    obtain ⟨V0, h0⟩ := (hO k M _ _ af j hL hF).2.1 ⟨O.comap ι, fun s => by
      rw [← j'.commutes, e1]
      exact V'.2.1 s, fun h => V'.2.2 (eq_top_iff.2 fun m' _ => (e1 m').1 (h ▸ ValuationSubring.mem_top _))⟩
    refine ⟨V0, O.comap ι, fun h => a ((r3 V').2 ⟨V0, h, ValuationSubring.ext _ _ fun m => ?_⟩), h0, fun z => ?_⟩
    · rw [← h0]
      change i m ∈ V'.1 ↔ j m ∈ O.comap ι
      rw [← r2, e1]
    · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hr]
      exact c _
  have hS' : S'.Nonempty := by
    obtain ⟨V0, h0⟩ := hS
    obtain ⟨O, h1⟩ := (hO k M _ _ af j hL hF).1 V0
    obtain ⟨V', h2⟩ := (hO k M' _ _ _ j' hL' r1).2.1 O
    refine ⟨V', (r3 V').2 ⟨V0, h0, ValuationSubring.ext _ _ fun m => ?_⟩⟩
    rw [← h1, ← h2]
    change j' (i m) ∈ O.1 ↔ j m ∈ O.1
    rw [r2]
  obtain ⟨r0, rfl⟩ : ∃ r0 : ℕ, m = r0 + 1 := ⟨m - 1, by omega⟩
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, u2⟩ := hUp l F _ hU
  obtain ⟨⟨b, hb⟩, -⟩ := hR l F r0 e _ F1 q he hU hq
  let π' : GaM M' →* F1 := q.comp ((ρ.subgroupMap V).comp r)
  have p1 : Continuous π' := hq.1.comp (((hc.comp continuous_subtype_val).subtype_mk _).comp g1)
  have p2 : Function.Surjective π' := hq.2.1.comp ((ρ.subgroupMap_surjective V).comp g2)
  have p3 : ∀ δ : GaM M', ρ (r δ) = 1 → π' δ = 1 := fun δ h => by
    change q (ρ.subgroupMap V (r δ)) = 1
    rw [show ρ.subgroupMap V (r δ) = 1 from Subtype.ext h, map_one]
  have hz : 2 * FunctionFieldAdelesRiemannRoch.gen k M' + S'.card ≤ (V.map ρ).index * r0 + 1 + 1 := by
    rw [hidx, show 2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card = r0 by omega] at r4
    zify
    linarith
  obtain ⟨γ', hγ'⟩ := g2 ⟨γ, v2 γ.2⟩
  have key := (hGen l k M' S' _ F1 b π' hS' (u2 F1 q hq).1 hb p1 p2 fun δ hδ => SufficientConditions.eq_of_forall_open_normal_mul_inv_mem fun N1 a1 a2 => by
    obtain ⟨c, hc1⟩ := (u2 F1 q hq).1 N1 a2 a1
    rw [inv_one, mul_one]
    refine hδ (N1.comap π') inferInstance (a2.preimage p1) ⟨c, by rw [Subgroup.index_comap_of_surjective _ p2, hc1]⟩
      fun V' O a b δ' c => ?_
    obtain ⟨V0, O0, d1, d2⟩ := ine V' O a b δ' c
    rw [Subgroup.mem_comap, p3 _ (hI V0 O0 _ d1 d2)]
    exact one_mem _).2 hz γ' (p3 _ (by rw [hγ']; exact γ.2)) (T.comp r).ker inferInstance
    ((v3.comp_continuous g1).isOpen_fiber 1)
    (by rw [Subgroup.index_ker]; exact IsPGroup.iff_card.1 (hP.to_subgroup _)) fun V' O a b δ' c => by
      obtain ⟨V0, O0, d1, d2⟩ := ine V' O a b δ' c
      exact v5 _ (n3 V0 O0 _ d1 d2)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hγ', v4 _ γ rfl] at key
  exact hγ key

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PerfectKernel₂
