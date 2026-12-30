import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Prolongation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem o0_z : ∃ ζ : ℕ → Qb p, ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m := by
  choose r hr using fun x : Qb p => IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  obtain ⟨z, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have e : ∀ n, r^[n] z ^ p ^ n = z := fun n => n.rec (pow_one z) fun n o => by rw [pow_succ', pow_mul, Function.iterate_succ_apply', hr, o]
  refine ⟨fun n => n.rec 1 fun n _ => r^[n] z, fun m => m.rec ⟨.one, h.pow_eq_one⟩ fun m _ => ⟨?_, (congrArg (· ^ p) (Function.iterate_succ_apply' r m z)).trans (hr _)⟩⟩
  rw [← orderOf_eq_prime_pow (x := r^[m] z) (by rw [e]; exact h.ne_one hp.out.one_lt) (by rw [pow_succ, pow_mul, e, h.pow_eq_one])]
  exact .orderOf _
theorem tower_condition_map_of_compatible {F Ω : Type} [Field F] [Algebra (Qb p) F] [Field Ω] [Algebra (Qb p) Ω] (j : F →ₐ[Qb p] Ω) {Γ : Set (RingAut F)} {Γ' : Set (RingAut Ω)} {C} {d : RingAut F} {d' : RingAut Ω} {m n} (h : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ a, γ' (j a) = j (γ a)) (e : ∀ a, d' (j a) = j (d a)) :
    CurveTowers.M.HasConjugateTails Γ C d m n → CurveTowers.M.HasConjugateTails Γ' (C.map j) d' m n := by
  rintro ⟨r, h1, w, h2, U, h3, h4, h5, h6, h7, h8, γ, h9⟩
  obtain ⟨V, hV⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (j : F →+* Ω) U
  replace hV : ∀ z, j z ∈ V ↔ z ∈ U := hV
  have lt : ∀ z, V.valuation (j z) < 1 ↔ U.valuation z < 1 := fun z => by rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, hV, map_eq_zero]
  have e1 : ∀ z, U.valuation z = 1 → V.valuation (j z) = 1 := fun z o => ((V.valuation_le_one_iff _).2 ((hV z).2 ((U.valuation_le_one_iff _).1 o.le))).antisymm (not_lt.1 fun q => ((lt z).1 q).ne o)
  have ep : ∀ (k : ℕ) a, (d' ^ k) (j a) = j ((d ^ k) a) := fun k => k.rec (fun _ => rfl) fun k o a => by rw [pow_succ, pow_succ]; exact (congrArg _ (e a)).trans (o _)
  choose g g1 g2 using fun s => h _ (γ s).2
  refine ⟨_, ⟨r, h1, rfl⟩, _, ⟨w, h2, rfl⟩, V, fun c => ⟨j.commutes c ▸ (hV _).trans (h3 c).1, fun o => by simpa using e1 _ ((h3 c).2 o)⟩, (hV w).2 h4, by simpa using (lt _).2 h5, (e r).trans (congrArg j h6), by simpa [ep] using (lt _).2 h7, ?_,
    fun s => ⟨g s, g1 s⟩, fun i k o => ?_⟩
  · rintro _ ⟨a, u, rfl⟩ v
    obtain ⟨a1, a2⟩ := h8 a u ((hV a).1 v)
    obtain ⟨b, b1, b', b2, b3, b4⟩ := a2 _ rfl
    refine ⟨Set.mem_of_eq_of_mem (ep _ a) ((hV _).2 a1), fun A q => ?_⟩
    have k := (Subring.closure_le (s := {r, w} ∪ algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}) (t := A.comap (j : F →+* Ω))).2 (by
      rintro _ ((rfl | rfl) | ⟨c, t, rfl⟩) <;> refine q.ge (Subring.subset_closure ?_)
      exacts [.inl (.inl rfl), .inl (.inr rfl), .inr ⟨c, t, (j.commutes c).symm⟩])
    exact ⟨_, k b1, _, k b2, e1 b b3, by simpa using (lt _).2 b4⟩
  obtain ⟨σ, s1, a, s2, s3⟩ := h9 i k o
  obtain ⟨σ', t1, t2⟩ := h σ s1
  refine ⟨σ', t1, a, s2, ?_⟩
  rintro s _ ⟨z, u, rfl⟩ v
  have := (lt _).2 (s3 s z u ((hV z).1 v))
  rw [map_sub, RingAut.mul_apply, ← ep, RingAut.mul_apply, RingAut.mul_apply, ← g2, ← t2, show j ((γ s).1⁻¹ z) = (g s)⁻¹ (j z) from (g s).eq_symm_apply.2 ((g2 s _).trans (congrArg j ((γ s).1.apply_symm_apply z)))] at this
  exact this
theorem continuous_character_eq_one_of_mem_proPKernel {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {S : Subgroup P} [CompactSpace S] {l : S →* Multiplicative ℤ_[p]} (c : Continuous l) (d : S) (h : d.1 ∈ ProPQuotientKernel p S) : l d = 1 := by
  obtain ⟨d, m, rfl⟩ : ∃ d' ∈ sInf {O : Subgroup S | IsOpenNormalOfPrimePowerIndex p O}, d' = d := h.imp fun _ o => ⟨o.1, Subtype.ext o.2⟩
  refine B.padicInt_eq_zero_of_forall_pow_dvd₆ fun k => (H.mem_level_iff_pow_dvd₂ l k d).1 (Subgroup.mem_sInf.1 m _ ⟨H.isOpen_level₃ c k, Subgroup.normal_comap _, ?_⟩)
  have : (LevelSubgroupAt l k).Normal := Subgroup.normal_comap _
  exact T1.G.index_eq_prime_pow_of_pow_mem (by simpa using B.relIndex_ne_zero_of_isOpen₂ (H.isOpen_level₃ c k) ⊤) fun u => ⟨k, pow_prime_pow_mem_levelSubgroup l k u⟩
omit hp in
theorem o0_of (rc : CurvesPositiveChar.ReductionBasicStatement) (st : B.ST) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (ft : FT) (rb : GoodReductionTowerFrames.NewBaseStatement) (me : LeadingTermsExist) (cr : B.CircleStatement) (br : B.FixedClassLinkStatement) : O0 := by
  classical
  intro p hp g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc pg v gv T S aT nS ra
  obtain ⟨X, i, ι, N, rfl, md, tN, hι, kn, ex⟩ := ft p g Ω P M h p2 gn mc v T gv aT
  obtain ⟨⟨k, _, ρ, hρ⟩, -⟩ := rc p
  obtain ⟨ζ, z⟩ := o0_z (p := p)
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨V, Y, i', ι', Λ, pV, hι', -, eg, ⟨N', md', nN⟩, la, vl⟩ := rb p X _ k ρ N z1 hρ md
  let f : Y.P →* X.P := V.toSubgroup.subtype.comp i'.toMonoidHom
  have cf : Continuous f := continuous_subtype_val.comp i'.continuous
  have kk : ProPQuotientKernel p ⊤ ≤ (ProPQuotientKernel p ⊤).comap f := by
    rintro _ ⟨d, m, rfl⟩
    exact ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun A n => Subgroup.mem_sInf.1 m _ (mk_lq ((f.comp (⊤ : Subgroup _).subtype).codRestrict ⊤ fun _ => trivial) ((cf.comp continuous_subtype_val).subtype_mk _) n), rfl⟩
  obtain ⟨N₂, n2, Φ, c, ph, tu, me⟩ := me p Y ζ z k ρ ((ProPQuotientKernel p ⊤).comap f) _ N' Λ hρ (by rw [eg, Nat.add_sub_cancel]; exact fun o => (hp.out.dvd_mul.1 o).elim pV pg)
    ⟨(B.kn_normal₂ ⊤).comap f, (isClosed_univ.isClosedMap_subtype_val _ (show IsClosed ((sInf {O : Subgroup (⊤ : Subgroup X.P) | IsOpenNormalOfPrimePowerIndex p O} : Subgroup _) : Set (⊤ : Subgroup X.P)) by rw [Subgroup.coe_sInf]; exact isClosed_biInter fun A n => A.isClosed_of_isOpen n.1)).preimage cf, kk, N', md'⟩ md' nN la vl
  let φ : Y.P →* P := i.symm.toMonoidHom.comp f
  have cφ : Continuous φ := i.symm.continuous.comp cf
  have iφ : ∀ d, i (φ d) = i' d := fun d => i.apply_symm_apply _
  have φi : Function.Injective φ := i.symm.injective.comp (Subtype.val_injective.comp i'.injective)
  have φo : IsOpenMap φ := i.symm.toHomeomorph.isOpenMap.comp (V.isOpen'.isOpenMap_subtype_val.comp i'.toHomeomorph.isOpenMap)
  let j := ι.comp ι'.toAlgHom
  have ac : ∀ u d, h u = φ d → ∀ a, u.1 (j a) = j (Y.T.af d a) := fun u d e a => ((hι _).2 u).symm.trans (congrArg ι (by rw [e, iφ]; exact ((hι' a).1 d).symm))
  have kS : (ProPQuotientKernel p ⊤).comap f ≤ (S.comap φ cφ).toSubgroup := fun d o => (kn.le o).elim fun x q => nS ((show x = φ d from i.injective (q.2.trans (iφ d).symm)) ▸ q.1)
  obtain ⟨H, l1, cH, e0⟩ := me (S.comap φ cφ) kS ⟨le_top, fun d _ => by
    obtain ⟨u, u1, u2⟩ := ra (φ d)
    have m : i (h u) ∈ X.TowerInertiaSet X.v := fun a o => by rw [← (hι _).1, map_sub, (hι a).2]; exact u1 _ ((hι a).1.trans_le o)
    obtain ⟨x, e⟩ := i'.surjective ⟨_, (tl p X _ V z1 pV).1 m⟩
    refine ⟨x, fun a o => by rw [(hι' _).2.1, map_sub, (hι' a).1, e]; exact m _ ((hι' a).2.1.ge.trans o), show φ (d * x⁻¹) ∈ S from ?_⟩
    rwa [map_mul, map_inv, show φ x = h u from i.injective ((iφ x).trans (congrArg _ e))]⟩
  obtain ⟨H', l2, mb⟩ := cr p Y ζ N₂ Φ c H z ph cH e0
  obtain ⟨O, l3, E, n, fE, bf⟩ := br p Y ζ N₂ Φ c H' z ph (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, q, -⟩ := mb; exact fun d o => (q.2 d o).1) tu mb
  have oS : O.toSubgroup ≤ (S.comap φ cφ).toSubgroup := l3.trans (l2.trans l1)
  let ε := (O.toSubgroup.equivMapOfInjective φ φi).symm
  have eε : ∀ y, φ (ε y) = y := fun y => congrArg Subtype.val (ε.symm_apply_apply y)
  have cε : Continuous fun y => (ε y).1 := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap cφ φi φo).isInducing.continuous_iff.2 (continuous_subtype_val.congr fun y => (eε y).symm)
  have ix : (O.toSubgroup.map φ).index * (2 * X.g - 2) = O.toSubgroup.index * (2 * Y.g - 2) := by
    rw [Subgroup.index_map_of_injective _ φi, show φ.range = V.toSubgroup.comap i.toMonoidHom from Subgroup.ext fun x => ⟨by rintro ⟨d, rfl⟩; exact show i (φ d) ∈ V.toSubgroup from iφ d ▸ (i' d).2,
      fun o => (i'.surjective ⟨_, o⟩).imp fun d e => i.injective ((iφ d).trans (congrArg _ e))⟩, Subgroup.index_comap_of_surjective _ i.surjective, eg, mul_assoc, ← Nat.mul_sub_one, mul_left_comm _ 2, Nat.mul_succ, Nat.add_sub_cancel]
  refine ⟨⟨O.toSubgroup.map φ, φo _ O.isOpen⟩, Subgroup.map_le_iff_le_comap.2 oS, .mk' (fun y => ofAdd (E (ε y))) fun a b => by rw [map_mul]; exact congrArg ofAdd ((fE.2 _ (ε a).2).2.2 _ (ε b).2), n,
    continuous_ofAdd.comp (fE.1.comp_continuous cε fun y => (ε y).2), fun l cl => ?_⟩
  have : CompactSpace (S.comap φ cφ).toSubgroup := isCompact_iff_compactSpace.1 (S.comap φ cφ).isClosed.isCompact
  let l' : (S.comap φ cφ).toSubgroup →* _ := l.comp (φ.subgroupComap S.toSubgroup)
  have cl' : Continuous l' := cl.comp ((cφ.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨G, hG⟩ : ∃ G : Y.P → ℤ_[p], ∀ d o, G d = (l' ⟨d, o⟩).toAdd := ⟨Function.extend Subtype.val (fun d => (l' d).toAdd) 0, fun d o => Subtype.val_injective.extend_apply _ _ ⟨d, o⟩⟩
  refine (bf G ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp (cl'.comp (continuous_inclusion oS))).congr fun d => (hG _ _).symm), fun a o => ⟨(fE.2 a o).1, ?_, fun b u => by
    rw [hG _ (oS o), hG _ (oS u), ← toAdd_mul, ← map_mul]; exact hG _ _⟩⟩).mono fun m ⟨θ, ψ, t1, t2, L, B, y, w, d, r, b1, b2, b3, b4, b5, b6, b7, b8, b9, tc⟩ => ⟨θ, ψ.comp ε.toMonoidHom, t1, fun x => (t2 _).trans ?_, ?_⟩
  · rw [hG _ (oS o), hG _ (oS (fE.2 a o).1)]
    exact congrArg _ (mul_inv_eq_one.1 (by rw [← map_inv, ← map_mul]; exact continuous_character_eq_one_of_mem_proPKernel cl' _ (proPKernel_le_proPKernel_of_le_open st isOpen_univ (S.comap φ cφ).isOpen (kk.trans kS) (ph.2.2.2 a))))
  · rw [hG _ (oS (ε.toMonoidHom x).2)]
    exact congrArg (fun t => θ ^ (E (ε x) + p ^ n * (l t).toAdd).appr m) (Subtype.ext (eε x))
  obtain ⟨u, hu⟩ : ∃ u, h u = φ d := mc.2.2.1 _
  have tL : ∀ a, ι' a ∈ N → a ∈ L := fun a o => b1 (n2 (nN a o))
  refine ⟨L.map (j : Y.T.KK →+* Ω), T ∪ B.image j, j y, ⟨j w, w, w.2, rfl⟩, u, ⟨d, d.2, hu.symm⟩, r, Finset.subset_union_left, le_antisymm (Subfield.map_le_iff_le_comap.2 (b2.le.trans (Subfield.closure_le.2 ?_))) (Subfield.closure_le.2 ?_),
    fun x => ⟨?_, fun o => ?_⟩, (map_ne_zero j).2 b4, ⟨_, b5, map_pow ..⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 ((IsPrimitiveRoot.coe_submonoidClass_iff.2 b6).map_of_injective (j : Y.T.KK →+* Ω).injective), (ac u d hu y).trans (by rw [b7, map_mul]),
    by rwa [show d = ε ⟨h u, d, d.2, hu.symm⟩ from Subtype.ext (φi (hu.symm.trans (eε ⟨_, _⟩).symm))] at b8, fun x o => (b9 _).trans (by rw [ac x _ (eε ⟨_, o⟩).symm]; exact (j : Y.T.KK →+* Ω).injective.eq_iff.symm), ?_⟩
  · rintro a (o | ⟨t, rfl⟩) <;> refine Subfield.subset_closure ?_
    exacts [.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem j o)), .inr ⟨t, (j.commutes _).symm⟩]
  · rintro a (o | ⟨t, rfl⟩)
    · obtain o | o := Finset.mem_union.1 o
      · obtain ⟨x, q, rfl⟩ := tN o
        exact ⟨ι'.symm x, tL _ (by simpa using q), congrArg ι (ι'.apply_symm_apply x)⟩
      obtain ⟨x, q, rfl⟩ := Finset.mem_image.1 o
      exact ⟨x, b2.ge (Subfield.subset_closure (.inl q)), rfl⟩
    exact ⟨_, b2.ge (Subfield.subset_closure (.inr ⟨t, rfl⟩)), j.commutes _⟩
  · rintro ⟨e, o, q⟩ _ ⟨a, t, rfl⟩
    exact (ac x e q.symm a).trans (congrArg j ((b3 e).1 o a t))
  · have : i (h x) ∈ V.toSubgroup := by
      have fV := Z.towerLayersStatement_holds p X V.toOpenSubgroup _ rfl
      have := fV.2.2.2.1
      obtain ⟨e, q, t⟩ := fV.2.2.2.2.1 (AlgEquiv.ofRingEquiv (f := X.T.af (i (h x))) fun a => by
        obtain ⟨b, eb⟩ := ι'.surjective a.1
        have m : b ∈ adjoin (Qb p) (N₂ : Set Y.T.KK) := ph.1.2.2.1.ge (subset_adjoin _ _ fun e _ => ι'.injective (((hι' b).1 e).trans (eb ▸ (fV.2.2.2.2.2.1 _).1 a.2 _ (i' e).2)))
        refine (ι : X.T.KK →+* Ω).injective (((hι _).2 x).trans ?_)
        rw [show algebraMap _ _ a = ι' b from eb.symm]
        exact (adjoin_le_iff (T := (AlgHom.equalizer ((x.1.restrictScalars (Qb p)).toAlgHom.comp j) j).toIntermediateField fun _ t => (map_inv₀ _ _).trans ((congrArg _ t).trans (map_inv₀ _ _).symm))).2 (fun a t => o _ ⟨a, b1 t, rfl⟩) m)
      rwa [X.T.inj (show X.T.af (i (h x)) = X.T.af e from RingEquiv.ext t)]
    obtain ⟨e, q⟩ := i'.surjective ⟨_, this⟩
    replace q : h x = φ e := i.injective ((iφ e).trans (congrArg _ q)).symm
    exact ⟨e, (b3 e).2 fun a t => (j : Y.T.KK →+* Ω).injective ((ac x e q a).symm.trans (o _ ⟨a, t, rfl⟩)), q.symm⟩
  have := tower_condition_map_of_compatible j (Γ' := {γ | ∀ z ∈ L.map (j : Y.T.KK →+* Ω), γ z = z}) (d' := u.1.toRingEquiv) (fun γ o => (ex ((ι'.symm.toRingEquiv.trans γ).trans ι'.toRingEquiv)).imp fun γ' q =>
    have k : ∀ a, γ' (j a) = j (γ a) := fun a => (q _).trans (congrArg (fun x => j (γ x)) (ι'.symm_apply_apply a)); ⟨by rintro _ ⟨a, t, rfl⟩; exact (k a).trans (congrArg j (o a t)), k⟩) (ac u d hu) tc
  rw [adjoin_map, Set.image_insert_eq, ← ix] at this
  exact this
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
