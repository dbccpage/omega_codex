import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.LyingOver.ClosedField

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.CurvesBelowTowersStatements IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem Sn_comap_of_continuous {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (f : H →* G) (c : Continuous f) (n : ℕ) : ∀ B, Birational₂.IsSubnormalUpToFiniteIndex n B → Birational₂.IsSubnormalUpToFiniteIndex n (B.comap f) := by
  induction n with
  | zero => rintro _ rfl; rfl
  | succ n ih =>
  rintro B ⟨a, D, le, st, sd⟩
  exact ⟨a.preimage c, _, Subgroup.comap_mono le, st.imp (Subgroup.relIndex_comap_ne_zero f) fun o => ⟨fun u m g => by
    simpa [Subgroup.mem_subgroupOf] using (show _ ∈ B from o.conj_mem ⟨f u, u.2⟩ m ⟨f g, g.2⟩)⟩, ih D sd⟩
variable {p n : ℕ} [hp : Fact p.Prime] {X : HyperbolicCurve}
theorem exists_finite_orbit_reps_places_over_cusps (X : HyperbolicCurve) : ∃ T : Set (ValuationSubring X.Ω), T.Finite ∧ ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∈ X.C → ∃ g ∈ Ge X.F, ∃ W ∈ T, ∀ x, g x ∈ W ↔ x ∈ V := by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : CharZero (algebraicClosure X.L X.Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure X.L X.Ω) := IsAlgClosure.isAlgClosed X.L
  obtain ⟨-, -, f⟩ := exists_genus_and_finite_places_above X.F X.one X.fg
  let r := fun V : ValuationSubring X.Ω => V.comap (algebraMap (GeometricFunctionField X.F) X.Ω)
  have al : Algebra.IsAlgebraic (GeometricFunctionField X.F) X.Ω := by
    let _ := (geometricFunctionFieldInclusion X.F).toAlgebra
    have : IsScalarTower X.F (GeometricFunctionField X.F) X.Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := X.F) _
  refine ⟨_, (f X.C X.fin).image fun P => Function.invFun r P.1, fun V v m => ?_⟩
  obtain ⟨g, e⟩ := exists_algEquiv_of_valuation_comap_eq (GeometricFunctionField X.F) al V _ (Function.invFun_eq (f := r) ⟨V, rfl⟩).symm
  exact ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes (geometricFunctionFieldInclusion X.F x), (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => g.commutes (algebraMap X.kb _ ⟨x, mem_algebraicClosure_iff.2 a⟩), _, ⟨placeBelowValuationSubring X.F v, m, rfl⟩, e⟩
set_option maxHeartbeats 400000 in
theorem lyingOver_two {Z : ClosedCurveField p} {ω : X.Ω ≃+* Z.Ω} {ι : X.G →* Z.Au} (i : ∀ g x, ι g (ω x) = ω (g x)) (c : ∀ x, ω x ∈ Z.ConstantField₃ ↔ IsAlgebraic X.L x) {B : Subgroup (padicAbsGaloisGroup p)} (sn : Birational₂.IsSubnormalUpToFiniteIndex n B)
    (hB : ∀ σ, σ ∈ B ↔ ∀ y a, Z.c a = ω (algebraMap X.L _ y) → σ a = a) : ∃ A, tbM (n + 1) X A ω ι := by
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have nG := Ge_normal₃ X.F
  have := compactSpace_Ge X.F
  obtain ⟨S, hS⟩ := X.fg
  have inj : Function.Injective ι := fun a b e => AlgEquiv.ext fun x => ω.injective (by rw [← i, e, i])
  have lc : ∀ g y, ∀ᶠ s in 𝓝 g, ι s y = ι g y := fun g => ω.surjective.forall.2 fun x => (RestrictedRamification.eventually_algEquiv_apply_eq₃ g x).mono fun s e => by rw [i, i, e]
  have rg : ∀ s : Z.Au, s ∈ Z.PointwiseFixingSubgroup (ω '' S) → (∀ y, s (ω (algebraMap X.L _ y)) = ω (algebraMap X.L _ y)) → s ∈ ι.range := fun s a b =>
    ⟨.ofRingEquiv (f := (ω.trans s.toRingEquiv).trans ω.symm) fun x => ω.symm_apply_eq.2 (ringHom_eq_on_adjoin (f := (s : Z.Ω →+* Z.Ω).comp ω) (g := ω) b (fun z m => mem_Fx_iff_forall_apply_eq.1 a _ ⟨z, m, rfl⟩) x (hS.ge x.2)),
      AlgEquiv.ext (ω.surjective.forall.2 fun x => (i _ x).trans (ω.apply_symm_apply _))⟩
  have ge : ∀ g, ι g ∈ Z.PointwiseFixingSubgroup Z.ConstantField₃ ↔ g ∈ Ge X.F := fun g => by
    rw [mem_Fx_iff_forall_apply_eq, mem_Ge_iff_fixes_algebraic, ω.surjective.forall]; simp only [c, i, ω.injective.eq_iff]
  have fS : ∀ g, ι g ∈ Z.PointwiseFixingSubgroup (ω '' S) := fun g => mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨x, m, rfl⟩; exact (i g x).trans (congrArg ω (g.commutes ⟨x, hS.le (subset_adjoin _ _ m)⟩)))
  have eJ : (Ge X.F).map ι = Z.PointwiseFixingSubgroup (ω '' S ∪ Z.ConstantField₃) := Subgroup.ext fun s => ⟨by rintro ⟨g, m, rfl⟩; exact mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 (fS g) x) (mem_Fx_iff_forall_apply_eq.1 ((ge g).2 m) x), fun m => by
    obtain ⟨g, rfl⟩ := rg s (Fx_le_Fx_of_subset Set.subset_union_left m) fun y => mem_Fx_iff_forall_apply_eq.1 m _ (.inr ((c _).2 (isAlgebraic_algebraMap y)))
    exact ⟨g, (ge g).1 (Fx_le_Fx_of_subset Set.subset_union_right m), rfl⟩⟩
  let w : Z.ValuationRings → ValuationSubring X.Ω := fun V => V.comap (ω : X.Ω →+* Z.Ω)
  have ws : Function.Surjective w := fun V => ⟨V.comap (ω.symm : Z.Ω →+* X.Ω), ValuationSubring.ext _ _ fun x => by simp [w]⟩
  have pl : ∀ V, IsPlaceTrivialOnConstants X.L (w V) ↔ IsPlaceTrivialOnConstants ℚ_[p] V := fun V => and_congr (not_congr ⟨fun e => eq_top_iff.2 fun x _ => (ω.surjective x).elim fun y o => o ▸ (e.ge trivial : y ∈ w V), fun e => e ▸ rfl⟩)
    (by rw [ω.surjective.forall]; simp only [isAlgebraic_padic_iff_mem_Cs, c]; rfl)
  have cm : ∀ g V, (w (ι g • V)).comap (algebraMap X.F X.Ω) = (w V).comap (algebraMap _ _) := fun g V => ValuationSubring.ext _ _ fun x =>
    (iff_of_eq (congrArg (· ∈ ι g • V) ((i g x).trans (congrArg ω (g.commutes x))).symm)).trans apply_mem_smul_valuationSubring_iff
  have sm : ∀ g V W, ι g • V = W ↔ ∀ x, g x ∈ w W ↔ x ∈ w V := fun g V W => by rw [smul_valuationSubring_eq_iff₂, ω.surjective.forall]; simp only [i]; rfl
  have ine : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ g : Ge X.F, (∀ x ∈ w V, (w V).valuation (g.1 x - x) < 1) ↔ ι g • V = V := fun V v g => ⟨fun h => (sm _ _ _).2 fun x => (ProPGroupsOfCurves.mem_valuationSubring_iff_map_mem _ g.1 h x).symm, fun h x m => by
    have a := ev_smul_apply_of_fixes_c v (fun a => mem_Fx_iff_forall_apply_eq.1 ((ge g).2 g.2) _ ⟨a, rfl⟩) m
    have b := valuation_sub_placeValue_lt_one v ((smul_valuationSubring_eq_iff₂.1 h _).2 m)
    rw [h] at a
    rw [or_lt, map_sub]
    have := V.valuation.map_sub_lt (a ▸ b) (valuation_sub_placeValue_lt_one v m)
    rw [sub_sub_sub_cancel_right] at this
    exact (congrArg (fun y => V.valuation (y - ω x)) (i g x).symm).trans_lt this⟩
  have d : Algebra.trdeg X.L X.Ω = 1 := (hs_tr X.F).symm.trans X.one
  obtain ⟨t, t1, t2⟩ := @sc_tr _ _ _ _ _ d S (hS ▸ X.g :)
  obtain ⟨T, fT, hT⟩ := exists_finite_orbit_reps_places_over_cusps X
  have st : ∀ g V, (IsPlaceTrivialOnConstants ℚ_[p] (ι g • V) ∧ (w (ι g • V)).comap (algebraMap X.F X.Ω) ∈ X.C) ↔ IsPlaceTrivialOnConstants ℚ_[p] V ∧ (w V).comap (algebraMap X.F X.Ω) ∈ X.C := fun g V =>
    and_congr ⟨fun v => by simpa using Pl_smul_valuationSubring v (ι g)⁻¹, fun v => Pl_smul_valuationSubring v _⟩ (by rw [cm])
  let A : CurveWithCusps Z := ⟨(Ge X.F).map ι, {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ (w V).comap (algebraMap X.F X.Ω) ∈ X.C}, ⟨_, S.finite_toSet.image _, eJ, _, ⟨t, t1, rfl⟩, fun a => t2 ((c t).1 (isAlgebraic_Qb_iff_mem_Cs.1 a))⟩,
    fun V v => ⟨v.1, by rintro _ ⟨g, -, rfl⟩; exact (st g V).2 v⟩, ⟨_, fT.image (Function.surjInv ws), fun V v => by
      obtain ⟨g, a, W, b, e⟩ := hT _ ((pl V).2 v.1) v.2
      exact ⟨_, ⟨g, a, rfl⟩, W, b, ((sm _ _ _).2 (by rwa [Function.surjInv_eq ws])).symm⟩⟩⟩
  let j := ι.comp (Ge X.F).subtype
  have ji : Function.Injective j := inj.comp Subtype.val_injective
  have op : ∀ U : Subgroup (Ge X.F), IsOpen (U : Set (Ge X.F)) → klJ X.F X.C ⊆ U → A.IsCoveringGroup (U.map j) := fun U o k => by
    obtain ⟨O, a, e⟩ := isOpen_induced_iff.1 o
    obtain ⟨D, b⟩ := hs_fin (a.mem_nhds ((Set.ext_iff.1 e 1).2 U.one_mem))
    refine ⟨by rintro _ ⟨g, -, rfl⟩; exact ⟨g, g.2, rfl⟩, ⟨ω '' D ∪ ω '' S, (D.finite_toSet.image _).union (S.finite_toSet.image _), fun s m => ?_⟩, ?_⟩
    · obtain ⟨g, r, rfl⟩ := eJ.ge (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)
      exact ⟨⟨g, r⟩, (Set.ext_iff.1 e _).1 (b g fun x u => ω.injective ((i g x).symm.trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inl (.inl ⟨x, u, rfl⟩))))), rfl⟩
    rintro V v u _ ⟨g, r, rfl⟩ h
    exact ⟨⟨g, r⟩, k ⟨_, (pl V).2 v, fun q => u ⟨v, q⟩, (ine V v ⟨g, r⟩).2 h⟩, rfl⟩
  have rB : (Z.res.comp ι).range ≤ B := by
    rintro _ ⟨g, rfl⟩
    exact (hB _).2 fun y a e => Z.c.injective ((c_res_eq_apply_c _ a).trans (by rw [e, i]; exact congrArg ω (g.commutes (algebraMap X.L X.F y))))
  have cL : ∀ y, ∃ a, Z.c a = ω (algebraMap X.L _ y) := fun y => (c _).2 (isAlgebraic_algebraMap y)
  refine ⟨A, i, c, fun q pq => ?_, rfl, ?_, fun g => ⟨fun s => ?_, st g⟩, ⟨?_, B, rB, .inl fun o => ?_, sn⟩, ⟨_, S.finite_toSet.image ω, fun s a b => rg s a fun y => (cL y).elim fun z e => by
    rw [← e, ← c_res_eq_apply_c, (hB _).1 (rB b) y z e]⟩, fun ⟨V, a, b⟩ => by obtain ⟨W, rfl⟩ := ws V; exact ⟨W, (pl W).1 a, b⟩⟩
  · obtain ⟨x, y, h⟩ := X.hyp q pq
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ pq, MaxProPUnramifiedKernel, Subgroup.mem_sInf] at h
    push Not at h
    obtain ⟨U, ⟨a, b, e, f⟩, h⟩ := h
    have r : A.J = (⊤ : Subgroup _).map j := by rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    refine ⟨_, op U b ((klI _ _).1 f), ⟨?_⟩, e.imp fun k e => by rw [r, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right, e], j x, ⟨x, x.2, rfl⟩, j y, ⟨y, y.2, rfl⟩,
      fun o => h ((Subgroup.mem_map_iff_mem ji).1 (by simpa only [map_mul, map_inv] using o))⟩
    rintro ⟨u, _⟩ ⟨v, m, rfl⟩ ⟨_, g, k, rfl⟩
    exact ⟨_, a.conj_mem v m ⟨g, k⟩, by rw [map_mul, map_mul, map_inv]; rfl⟩
  · rw [f_ker, Subgroup.map_map, klE]
    refine le_antisymm (fun s m => ?_) (le_sInf ?_)
    · obtain ⟨g, -, rfl⟩ := Subgroup.mem_sInf.1 m _ (op ⊤ isOpen_univ fun _ _ => trivial)
      exact ⟨g, Subgroup.mem_sInf.2 fun U u => (Subgroup.mem_map_iff_mem ji).1 (Subgroup.mem_sInf.1 m _ (op U u.2.1 u.2.2.2)), rfl⟩
    rintro H ⟨-, ⟨D, f, a⟩, b⟩ _ ⟨g, m, rfl⟩
    have o : IsOpen (H.comap j : Set (Ge X.F)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (((continuous_subtype_val.tendsto (1 : Ge X.F)).eventually ((eventually_all_finite f).2 fun y _ => lc 1 y)).mono fun u e =>
      a _ (mem_Fx_iff_forall_apply_eq.2 fun x k => k.elim (fun k => by simpa [j] using e x k) (mem_Fx_iff_forall_apply_eq.1 ((ge u).2 u.2) x)))
    have := Subgroup.quotient_finite_of_isOpen _ o
    have : (H.comap j).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine (H.comap j).normalCore_le (Subgroup.mem_sInf.1 m _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o)), fun _ _ _ => trivial, ?_⟩)
    rintro u ⟨V, v1, v2, v3⟩ y
    obtain ⟨V, rfl⟩ := ws V
    have v := (pl V).1 v1
    exact b (ι y • V) (Pl_smul_valuationSubring v _) (fun k => v2 ((st _ V).1 k).2) _ ⟨_, (y * u * y⁻¹).2, rfl⟩ (by simp [j, mul_smul, (ine V v u).1 v3])
  · refine ⟨fun ⟨u, m, e⟩ => ⟨_, nG.conj_mem' u m g, by simp [e, mul_assoc]⟩, ?_⟩
    rintro ⟨u, m, rfl⟩
    exact ⟨_, nG.conj_mem u m g, by simp⟩
  · have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
    exact (isCompact_range (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ (Z.res.comp ι) fun g a => (lc g (Z.c a)).mono fun s e => Z.c.injective ((c_res_eq_apply_c (ι s) a).trans (e.trans (c_res_eq_apply_c (ι g) a).symm)))).isClosed
  obtain ⟨D, a, b⟩ := openImage_empty_top X.toFd
  have := isAlgebraic_adjoin (K := X.L) (S := ((∅ : Finset X.Ω) : Set X.Ω)) (by simp)
  choose f hf using fun z : D => (c z).2 (isIntegral_trans _ (a z z.2).isIntegral).isAlgebraic
  let U := ⨅ z : D, MulAction.stabilizer (padicAbsGaloisGroup p) (f z)
  have := U.quotient_finite_of_isOpen (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
  refine U.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_right U _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left ?_ o)))
  rintro σ ⟨u, v⟩
  obtain ⟨τ, e⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := Z.Ω) σ.toRingEquiv
  obtain ⟨s, -, k⟩ := b (.ofRingEquiv (f := (ω.trans τ).trans ω.symm) fun y => ω.symm_apply_eq.2 ((cL y).elim fun z r => (congrArg τ r.symm).trans ((e z).trans ((congrArg Z.c ((hB σ).1 v y z r)).trans r)))) (by simp)
    fun x m => ω.symm_apply_eq.2 ((congrArg τ (hf ⟨x, m⟩).symm).trans ((e _).trans ((congrArg Z.c (Subgroup.mem_iInf.1 u ⟨x, m⟩)).trans (hf _))))
  refine ⟨s, AlgEquiv.ext fun z => Z.c.injective ((c_res_eq_apply_c _ z).trans ?_)⟩
  obtain ⟨x, r⟩ := ω.surjective (Z.c z)
  exact (congrArg (ι s) r.symm).trans ((i s x).trans ((congrArg ω (k x (((c x).1 ⟨z, r.symm⟩).tower_top _))).trans ((ω.apply_symm_apply _).trans ((congrArg τ r).trans (e z)))))
theorem exists_curveWithCusps_of_tower (X : HyperbolicCurve) (t : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) : ∃ (Z : ClosedCurveField p) (A : CurveWithCusps Z) (ω ι : _), tbM (n + 2) X A ω ι := by
  obtain ⟨_, _, _, al, sn⟩ := auxiliary_proposition_holds ℚ_[p] X.L X.kb n t
  have : IsAlgClosure ℚ_[p] X.kb := ⟨IsAlgClosure.isAlgClosed X.L, .trans ℚ_[p] X.L _⟩
  obtain ⟨e⟩ : Nonempty (Qb p ≃ₐ[ℚ_[p]] X.kb) := ⟨IsAlgClosure.equiv _ _ _⟩
  let _ : Algebra (Qb p) X.kb := e.toRingHom.toAlgebra
  let _ : Algebra (Qb p) X.Ω := (X.kb.val.toRingHom.comp e.toRingHom).toAlgebra
  let _ : Algebra ℚ_[p] X.Ω := ((algebraMap (Qb p) X.Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) X.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Qb p) X.kb X.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Qb p) X.kb := ⟨e.surjective.forall.2 fun x => isAlgebraic_algebraMap x⟩
  have d : Algebra.trdeg (Qb p) X.Ω = 1 := by
    have := (hs_tr X.F).symm.trans X.one
    rw [← trdeg_add_eq X.L X.kb (A := X.Ω), trdeg_eq_zero, zero_add] at this
    rw [← trdeg_add_eq (Qb p) X.kb (A := X.Ω), trdeg_eq_zero, zero_add, this]
  obtain ⟨ζ, z⟩ := exists_compatible_primitiveRoots_prime_pow p
  have q : ∀ y, algebraMap ℚ_[p] X.Ω y = algebraMap X.F X.Ω (algebraMap X.L _ (algebraMap _ _ y)) := fun y => congrArg Subtype.val ((e.commutes y).trans (IsScalarTower.algebraMap_apply ℚ_[p] X.L X.kb y))
  let Z : ClosedCurveField p := { Ω := X.Ω, dim := d, ζ := ζ, ep := z }
  obtain ⟨A, h⟩ := lyingOver_two (X := X) (Z := Z) (ω := .refl _) (ι := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun y => (congrArg g (q y)).trans ((g.commutes _).trans (q y).symm)) fun _ _ => rfl) (fun _ _ => rfl)
    (fun x => ⟨fun ⟨a, r⟩ => mem_algebraicClosure_iff.1 ((show (e a).1 = x from r) ▸ (e a).2), fun a => (e.surjective ⟨x, mem_algebraicClosure_iff.2 a⟩).imp fun _ r => congrArg Subtype.val r⟩)
    (Sn_comap_of_continuous e.autCongr.toMonoidHom (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun s x => (RestrictedRamification.eventually_algEquiv_apply_eq₃ s (e.symm x)).mono fun _ r => congrArg e r) _ _ sn) fun σ => ⟨fun h y a r => by
      simpa using (show e (σ (e.symm (e a))) = e a from h ⟨_, y, Subtype.ext r.symm⟩), by
      rintro h ⟨_, y, rfl⟩
      exact (congrArg e (h y (e.symm (algebraMap _ _ y)) (congrArg Subtype.val (e.apply_symm_apply (algebraMap X.L X.kb y))))).trans (e.apply_symm_apply _)⟩
  exact ⟨Z, A, _, _, h⟩
theorem mapOfConstants_holds_of (ta : TA) : MapOfConstants := fun _ _ _ X Y α p2 x y af nt k =>
  let ⟨_, _, _, _, M⟩ := exists_curveWithCusps_of_tower X x
  let ⟨_, _, _, _, M'⟩ := exists_curveWithCusps_of_tower Y y
  exists_lyingOver_of_hasTameConstantExtension M M' ta p2 α af nt k
end ProPGrothendieck.CurvesOverTowers
