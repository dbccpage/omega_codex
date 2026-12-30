import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {P Q E : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (μ : E →* MulAut P) (κ : E →* MulAut Q) (φ : P →* Q) (N : Subgroup E)
def ScD : Prop := (Continuous fun z : E × P => μ z.1 z.2) ∧ (Continuous fun z : E × Q => κ z.1 z.2) ∧ IsClosedSubnormal N ∧ NearlyCommutesWith μ κ φ N ∧ MulAut.conj.range.relIndex (N.map κ) = 0
variable {μ κ φ N} [IsTopologicalGroup E] [CompactSpace E]
theorem sc_cut (d : ScD μ κ φ N) (V : OpenSubgroup E) : ScD (μ.comp V.toSubgroup.subtype) (κ.comp V.toSubgroup.subtype) φ (N.comap V.toSubgroup.subtype) := by
  obtain ⟨a, b, ⟨s, c, c0, c1, c2⟩, i, r⟩ := d
  refine ⟨a.comp (continuous_subtype_val.prodMap continuous_id), b.comp (continuous_subtype_val.prodMap continuous_id),
    ⟨s, fun n => (c n).comap V.toSubgroup.subtype, by simp [c0], by simp [c1], fun n => ⟨(c2 n).1.preimage continuous_subtype_val, Subgroup.comap_mono (c2 n).2.1, fun g x y z => (c2 n).2.2 g x y z⟩⟩,
    fun U => (i U).elim fun W w => ⟨W.comap V.toSubgroup.subtype continuous_subtype_val, fun n x y => w n x y⟩, by_contra fun o => ?_⟩
  rw [← Subgroup.map_map, Subgroup.map_comap_eq, Subgroup.range_subtype, ← Subgroup.relIndex_comap] at o
  rw [← Subgroup.relIndex_comap] at r
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have := Subgroup.finiteIndex_of_finite_quotient (H := V.toSubgroup)
  exact Subgroup.relIndex_ne_zero_trans o (by rw [Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero) r
variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [T2Space Q]
theorem sc_near (d : ScD μ κ φ N) (W : OpenSubgroup E) : ∃ (U : OpenSubgroup P) (U' : OpenSubgroup Q), ∀ g, (∀ u, u⁻¹ * μ g u ∈ U) → (∀ u, u⁻¹ * κ g u ∈ U') → ∃ w ∈ W, μ w = μ g ∧ κ w = κ g := by
  have one : ∀ {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [TotallyDisconnectedSpace R] [T2Space R] (k : MulAut R),
      (∀ (U : OpenSubgroup R) u, u⁻¹ * k u ∈ U) → k = 1 := fun k h => MulEquiv.ext fun u => by_contra fun n => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := u⁻¹ * k u)) fun e => n (inv_mul_eq_one.1 e.symm).symm
    exact hU (h U.toOpenSubgroup u) rfl
  obtain ⟨⟨U, U'⟩, h⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun z : OpenSubgroup P × OpenSubgroup Q => {g | (∀ u, u⁻¹ * μ g u ∈ z.1) ∧ ∀ u, u⁻¹ * κ g u ∈ z.2})
    (U := ((W.toSubgroup ⊔ (μ.prod κ).ker : Subgroup E) : Set E))
    (fun a b => ⟨a ⊓ b, fun g m => ⟨fun u => (m.1 u).1, fun u => (m.2 u).1⟩, fun g m => ⟨fun u => (m.1 u).2, fun u => (m.2 u).2⟩⟩)
    (fun z => by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun u => z.1.isClosed.preimage (continuous_const.mul (d.1.comp (.prodMk_left u)))).inter
        (isClosed_iInter fun u => z.2.isClosed.preimage (continuous_const.mul (d.2.1.comp (.prodMk_left u)))))
    fun g m => (Subgroup.isOpen_mono le_sup_left W.isOpen).mem_nhds (Subgroup.mem_sup_right (Prod.ext (one _ fun U => (Set.mem_iInter.1 m (U, ⊤)).1) (one _ fun U => (Set.mem_iInter.1 m (⊤, U)).2)))
  refine ⟨U, U', fun g a b => ?_⟩
  obtain ⟨w, x, y, z, rfl⟩ := (Subgroup.mul_normal _ _).le (h ⟨a, b⟩)
  exact ⟨w, x, by simp [show μ y = 1 from congrArg Prod.fst z], by simp [show κ y = 1 from congrArg Prod.snd z]⟩
end
variable {p : ℕ} [Fact p.Prime] {P Q E : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {μ : E →* MulAut P} {κ : E →* MulAut Q} {φ : P →* Q} {N : Subgroup E}
theorem sc_core (s0c : S0c) (hp : p ≠ 2) {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p ∅ k) {D : Set (ValuationSubring L)} {g : ProPGrothendieck.Ge L →* P} (G₀ : IsProPCurveGroup p D g)
    (c : Continuous φ) (na : ∃ a b, φ (a * b) ≠ φ (b * a)) (d : ScD μ κ φ N)
    (H : HoldsNearIdentity₃ X fun s => ∀ (a : MulAut P) (b : MulAut Q), CarriesHomTo s g (a ∘ g) → CarriesHomTo s k (b ∘ k) → ∃ e, μ e = a ∧ κ e = b) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (φ ∘ g) k := by
  obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X hp _ _ Q k G
  obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X hp _ _ P g G₀
  obtain ⟨A, tg, pk, on, ca, -⟩ := exists_curve_model_baseChange existsUnramifiedContinuousMap_holds hp G
  obtain ⟨A₀, tg₀, pk₀, -, ca₀, -⟩ := exists_curve_model_baseChange existsUnramifiedContinuousMap_holds hp G₀
  let A₁ : Cu X Q := ⟨A₀.t, A₀.B, A₀.J, φ ∘ A₀.π, A₀.mp.rc, A₀.mp.ft, A₀.mp.ne, fun s a s' b => (congrArg φ (A₀.mp.mul s a s' b)).trans (map_mul φ _ _),
    fun U => A₀.mp.con (U.comap φ c), fun V v s a b => (congrArg φ (A₀.mp.ur V v s a b)).trans (map_one φ)⟩
  have n1 : A₁.CurveMapAuxCondition := by
    obtain ⟨a, b, e⟩ := na
    obtain ⟨a, rfl⟩ := G₀.2.2.1 a
    obtain ⟨b, rfl⟩ := G₀.2.2.1 b
    refine ⟨_, (pk₀ a).1, _, (pk₀ b).1, ?_⟩
    change φ (A₀.π _) * φ (A₀.π _) ≠ φ (A₀.π _) * φ (A₀.π _)
    rwa [(pk₀ a).2, (pk₀ b).2, ← map_mul φ, ← map_mul φ]
  have nc : ∀ V, ¬ A.IsCuspPlace V := fun V ⟨v, s, m, e, n⟩ => by
    obtain ⟨u, rfl⟩ := on s m
    exact n ((pk u).2.trans (G.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v) id u ((SurfaceActionLimitTower.GeometricIsomorphismCriterion.inertia_iff_decomposition v _).2 fun z => (smul_valuationSubring_eq_iff₂.1 e z).symm))))
  obtain ⟨n, a, b, hQ, s, ⟨S⟩⟩ := isProPSurfaceGroup_of_complete_curve hp tg (curveMapAuxCondition_transfer tg n1) nc
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := n, a := a, b := b, odd := hp, pro := hQ, sf := s }
  obtain ⟨r, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  have ch : SubgroupLayerCondition (⊤ : Subgroup Q) := fun _ _ _ => Iff.rfl
  obtain ⟨⟨_, _, _, l⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y S sx ch
  obtain ⟨U, hU⟩ := exists_openSubgroup_trivialOnFrattini l isOpen_univ ch
  have ev : ∀ᶠ e in 𝓝 (1 : E), ∀ y ∈ Set.univ, y⁻¹ * κ e y ∈ U := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
    (U.isOpen.preimage (continuous_snd.inv.mul d.2.1)).mem_nhds (by simp)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 ev)
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have d' := sc_cut d V.toOpenSubgroup
  obtain ⟨θ, hθ⟩ := s0c p Y S ⊤ r x sx ch X A tg nc P V.toSubgroup A₀ _ _ _ tg₀ ⟨d'.1, d'.2.1, fun e => hU _ (d.2.1.comp (.prodMk_right e.1)) fun u => interior_subset (hV e.2) u trivial, fun W => by
    obtain ⟨U₀, U₁, w⟩ := sc_near d ⟨W.toSubgroup.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
    obtain ⟨S, f, h⟩ := Eventually.and (f := nearOneFilter₂ X) H (Eventually.and (f := nearOneFilter₂ X) ((galoisActionAndLayers_holds p X hp P A₀ tg₀).2.2.1 U₀).1 ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 U₁).1)
    refine ⟨S, f, fun s m => ?_⟩
    obtain ⟨h1, ⟨a, a1, a2⟩, b, b1, b2⟩ := h s m
    obtain ⟨e, rfl, rfl⟩ := h1 a b (ca₀ s a a1) (ca s b b1)
    obtain ⟨_, ⟨y, y1, rfl⟩, y2, y3⟩ := w e a2 b2
    exact ⟨y, y1, y2 ▸ a1, y3 ▸ b1⟩⟩ d'.2.2.1 A₁ φ c ⟨rfl, rfl, rfl, rfl⟩ n1 d'.2.2.2.1 d'.2.2.2.2
  refine ⟨θ, fun u => ?_⟩
  obtain ⟨s, m, a, b⟩ := hθ _ (pk₀ u).1
  obtain ⟨v, rfl⟩ := on s m
  exact ⟨v, a, (pk v).2.symm.trans (b.trans (congrArg φ (pk₀ u).2))⟩
theorem sc_bar (s0c : S0c) (hp : p ≠ 2) {k K Ω : Type} [Field k] [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω]
    (sp : ProPGrothendieck.IsSubPadic p k) (i : K →+* Qb p) {M L : IntermediateField K Ω} {h : ProPGrothendieck.Ge M →* Q} (G : GaloisHomCondition p ∅ h) {D : Set (ValuationSubring L)} {g : ProPGrothendieck.Ge L →* P} (G₀ : GaloisHomCondition p D g)
    (cφ : Continuous φ) (na : ∃ a b, φ (a * b) ≠ φ (b * a)) (sd : ScD μ κ φ N) (S : Finset Ω)
    (H : ∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → ∃ e, CarriesHomTo s g (μ e ∘ g) ∧ CarriesHomTo s h (κ e ∘ h)) : ∃ θ : Ω ≃ₐ[K] Ω, CarriesHomTo θ (φ ∘ g) h := by
  have : CharZero K := i.charZero
  have := G.1.2.2.2.1
  have d : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K M, G.1.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (by rw [G.1.2.1]; exact one_ne_zero) : Algebra.Transcendental K M).transcendental
  replace hx : Transcendental K x.1 := fun a => hx (isAlgebraic_iff.2 a)
  obtain ⟨-, Z, z1, z2, z3⟩ := exists_countable_set_determining_hom G
  obtain ⟨-, Z₀, y1, y2, y3⟩ := exists_countable_set_determining_hom G₀
  obtain ⟨T, hT⟩ := G.1.1
  obtain ⟨T₀, hT₀⟩ := G₀.1.1
  obtain ⟨X, ι, J, hJ, tx, R, fR, hR⟩ := exists_embedding_near_one_descends sp i d hx ((z1.union y1).union ((T.countable_toSet.union T₀.countable_toSet).union S.countable_toSet))
  obtain ⟨_, r, ⟨cv, -⟩, rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx groupInvariantUnderConstantChange_holds hp G
  have G' : GaloisHomCondition p ∅ (h.comp r) := by
    obtain ⟨l, a1, a2⟩ := groupInvariantUnderConstantChange_holds p K Ω Q M ∅ h hp ⟨ι⟩ G (Qb p) X.Ω ι J _ ∅ ⟨.id _⟩ hJ rfl ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Set.finite_empty⟩ fun V _ => by simp
    rwa [show h.comp r = l from MonoidHom.ext fun u => (a2 u).elim fun v o =>
      (congrArg h (Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (o.1 z))))).trans o.2]
  obtain ⟨D', r₀, G₀', rs₀, hr₀, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx groupInvariantUnderConstantChange_holds hp G₀
  have ca : ∀ {M : IntermediateField K Ω} {M' : IntermediateField (Qb p) X.Ω} {Q : Type} {h : ProPGrothendieck.Ge M → Q} {κ : Q → Q} {r : ProPGrothendieck.Ge M' → ProPGrothendieck.Ge M} {Z T : Set Ω} {s : Ω ≃ₐ[k] Ω} {s' : X.Au},
      Function.Surjective r → (∀ u z, J ((r u).1 z) = u.1 (J z)) → (∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge M, u.1 z ∈ Z) → (∀ u v : ProPGrothendieck.Ge M, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v) → adjoin K T = M →
      (∀ z ∈ T, s z = z) → (∀ z ∈ Z, J (s z) = s' (J z)) → CarriesHomTo s' (h ∘ r) (κ ∘ h ∘ r) → CarriesHomTo s h (κ ∘ h) := fun {M M' Q h κ r Z T s s'} rs hr z2 z3 e f a b u => by
    obtain ⟨u, rfl⟩ := rs u
    obtain ⟨v', b1, b2⟩ := b u
    obtain ⟨v, hv⟩ := exists_conj_of_mapsTo_intermediateField s.toRingEquiv (e ▸ map_mem_adjoin_of_fix_generators (K := K) (S := T) (f := s.toRingEquiv) (fun c => (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := K)
      ((((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := Ω)).algHom s.toAlgHom).tower_top K)).imp fun _ => Eq.symm) f) (r u)
    refine ⟨v, hv, (congrArg κ (z3 _ _ fun z m => J.injective (s'.injective ?_))).trans b2⟩
    rw [hr, ← b1, ← a z m, ← hr, ← a _ (z2 z m v)]
    exact congrArg J (hv z).symm
  have uq : ∀ {M : IntermediateField K Ω} {Q : Type} [Group Q] {h : ProPGrothendieck.Ge M → Q} {a b : MulAut Q} {s : Ω ≃ₐ[k] Ω}, Function.Surjective h → CarriesHomTo s h (a ∘ h) → CarriesHomTo s h (b ∘ h) → a = b :=
    fun {M Q _ h a b s} o x y => inv_injective (MulEquiv.ext (o.forall.2 fun u => by
      obtain ⟨v, v1, v2⟩ := x u
      obtain ⟨w, w1, w2⟩ := y u
      obtain rfl : v = w := Subtype.ext (AlgEquiv.ext fun z => s.injective ((v1 z).symm.trans (w1 z)))
      exact (a.symm_apply_eq.2 v2.symm).trans (b.symm_apply_eq.2 w2.symm).symm))
  obtain ⟨θ', hθ'⟩ := sc_core s0c hp G' G₀' cφ na sd (by
    refine ⟨R ∪ J '' (T ∪ T₀ ∪ S), fR.union (((T.finite_toSet.union T₀.finite_toSet).union S.finite_toSet).image _), fun s' m κ κ' a b => ?_⟩
    obtain ⟨s, hs⟩ := hR s' (Fx_le_Fx_of_subset Set.subset_union_left m)
    have f : ∀ z ∈ (T ∪ T₀ ∪ S : Set Ω), s z = z := fun z y => J.injective ((hs z (.inr y)).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨z, y, rfl⟩)))
    exact (H s fun z y => f z (.inr y)).imp fun e o => ⟨uq G₀.2.2.1 o.1 (ca rs₀ hr₀ y2 y3 hT₀ (fun z y => f z (.inl (.inr y))) (fun z y => hs z (.inl (.inr y))) a),
      uq G.2.2.1 o.2 (ca rs hr z2 z3 hT (fun z y => f z (.inl (.inl y))) (fun z y => hs z (.inl (.inl y))) b)⟩)
  obtain ⟨y, hy⟩ := mem_range_of_fixed_by_automorphisms hJ d X.dim tx (y := θ' (J x)) fun σ τ a b => by
    have a' : ∀ c, τ.symm (algebraMap _ _ c) = algebraMap _ _ (σ.symm c) := fun c => τ.symm_apply_eq.2 (by rw [a, σ.apply_symm_apply])
    have b' : ∀ z, τ.symm (J z) = J z := fun z => τ.symm_apply_eq.2 (b z).symm
    let θ : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := (τ.symm.trans θ'.toRingEquiv).trans τ) fun c => by
      change τ (θ' (τ.symm _)) = _
      rw [a', θ'.commutes, a, σ.apply_symm_apply]
    have := fixed_tower_holds p (Qb p) X.Ω Q _ ∅ _ hp ⟨.id _⟩ G' (by obtain ⟨u, v, n⟩ := na; exact ⟨φ u, φ v, by rwa [← map_mul, ← map_mul]⟩) _ _ θ θ' G₀'.1.1 (fun u => ?_) hθ' (J x)
      fun u _ => u.1.commutes ⟨_, subset_adjoin _ (J '' M) ⟨x, x.2, rfl⟩⟩
    · exact (congrArg (fun z => τ (θ' z)) (b' x)).symm.trans this
    obtain ⟨u1, e1⟩ := exists_conj_of_mapsTo_intermediateField τ (map_mem_adjoin_of_fix_generators (S := J '' L) (f := τ) (fun c => ⟨_, a c⟩) fun _ ⟨z, _, e⟩ => e ▸ b z) u
    obtain ⟨v1, e2, e3⟩ := hθ' u1
    obtain ⟨v, e4⟩ := exists_conj_of_mapsTo_intermediateField τ.symm (map_mem_adjoin_of_fix_generators (S := J '' M) (f := τ.symm) (fun c => ⟨_, a' c⟩) fun _ ⟨z, _, e⟩ => e ▸ b' z) v1
    refine ⟨v, fun z => (e1 _).trans (congrArg τ ((e2 _).trans (congrArg θ' (e4 z)))), ?_⟩
    have q1 : r v = r v1 := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr v1, ← b' z, e4, ← hr, b']))
    have q2 : r₀ u1 = r₀ u := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr₀ u, ← b z, e1, ← hr₀, b]))
    exact (congrArg h q1).trans (e3.trans (congrArg (fun w => φ (g w)) q2))
  have ty : Transcendental K y := fun o => tx ((isAlgebraic_algHom_iff θ'.toAlgHom θ'.injective).1
    (show IsAlgebraic _ (θ' _) from hy ▸ o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)))
  obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extending_apply_eq d (.refl K) hx ty
  obtain ⟨w, hw⟩ := exists_algEquiv_of_embeddings_agree (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d _ hx) (J.comp s) ((θ' : X.Ω →+* X.Ω).comp J) (fun c => by
    change θ' (J _) = J (s _)
    rw [s1, hJ, θ'.commutes, ← hJ]; rfl) (hy.symm.trans (congrArg J s2.symm))
  replace hw : ∀ z, J (s (w z)) = θ' (J z) := hw
  refine ⟨.ofRingEquiv (f := w.toRingEquiv.trans s) fun c => (congrArg s (w.commutes (algebraMap K _ c))).trans (s1 c), fun u => ?_⟩
  obtain ⟨u, rfl⟩ := rs₀ u
  obtain ⟨v, e1, e2⟩ := hθ' u
  refine ⟨r v, fun z => J.injective ?_, e2⟩
  change J ((r₀ u).1 (s (w z))) = J (s (w ((r v).1 z)))
  rw [hr₀, hw, hw, hr, e1]
end ProPGrothendieck.HyperbolicCurves
