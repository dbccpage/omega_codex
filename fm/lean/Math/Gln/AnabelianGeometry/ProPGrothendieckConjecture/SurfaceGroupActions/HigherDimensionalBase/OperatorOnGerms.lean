import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.PointOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C IntermediateField
open scoped Pointwise Topology
theorem lineOperator_hasOpenSymplecticImage {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (π : E →* G) (c : Continuous π) (o : IsOpen (π.range : Set G)) : IsOpenMap π := by
  have c' : Continuous π.rangeRestrict := c.subtype_mk _
  exact o.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' π.rangeRestrict_surjective)).isOpenMap
variable {p : ℕ} [Fact p.Prime]
theorem nv_comp_subtype_iff {E n : Type} [Group E] [TopologicalSpace E] [Fintype n] [DecidableEq n] (H B : Subgroup E) (r : E →* padicAbsGaloisGroup p) (ρ : E →* Matrix n n ℚ_[p]) (c : Continuous r)
    (u : ∀ e ∈ B, r e = 1 → ρ e = 1) (g : ∀ U ∈ 𝓝 (1 : H), ∀ᶠ σ in 𝓝 1, ∃ e ∈ U, e.1 ∈ B ∧ r e = σ) {B' : Set H} {r' : H → padicAbsGaloisGroup p} (hB : ∀ e, e ∈ B' ↔ e.1 ∈ B) (hr : ∀ e, r' e = r e) (R) :
    EventuallyMatrixRelation B' r' (ρ.comp H.subtype) R ↔ EventuallyMatrixRelation B r ρ R := by
  refine exists_congr fun P => ⟨fun k => ?_, fun k => ?_⟩
  · have := g _ k
    rw [← map_one r] at this
    filter_upwards [c.continuousAt.eventually this] with e ⟨d, a, b, z⟩ m
    have w : ρ e = ρ d := by
      have := u (d.1⁻¹ * e) (mul_mem (inv_mem b) m) (by rw [map_mul, map_inv, z, inv_mul_cancel])
      rw [← mul_inv_cancel_left d.1 e, map_mul, this, mul_one]
    rw [w, ← z, ← hr]
    exact a ((hB d).2 b)
  · filter_upwards [(continuous_subtype_val.continuousAt (x := (1 : H))).eventually k] with e a m
    rw [hr]
    exact a ((hB e).1 m)
theorem trdeg_eq_one_of_isAlgebraic {X : ClosedCurveField p} (F : IntermediateField ℚ_[p] X.Ω) [Algebra.IsAlgebraic F X.Ω] : Algebra.trdeg ℚ_[p] F = 1 := by
  have a := trdeg_add_eq ℚ_[p] F (A := X.Ω)
  have b := trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω)
  rw [trdeg_eq_zero, zero_add, X.dim] at b
  rw [trdeg_eq_zero (R := F), add_zero] at a
  rw [a, ← b]
theorem comap_notMem_poles_iff {X : ClosedCurveField p} {F : IntermediateField ℚ_[p] X.Ω} {u : X.Ω} (m : u ∈ F) (t : Transcendental (Qb p) u) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) :
    V.comap (algebraMap F X.Ω) ∉ (fun W : X.ValuationRings => W.comap (algebraMap F X.Ω)) '' X.PP u⁻¹ {0} ↔ V ∈ X.PP u Set.univ := by
  refine ⟨fun k => ⟨v, by_contra fun h => k ⟨V, ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v h⟩, rfl⟩, trivial⟩, fun k ⟨U, w, e⟩ => ?_⟩
  have h : u ∈ U := (SetLike.ext_iff.1 e ⟨u, m⟩).2 k.2.1
  rcases Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2) with z | z
  · exact t (inv_eq_zero.1 z ▸ isAlgebraic_zero)
  · exact z (by rwa [inv_inv])
theorem operatorsAlongLine_of_inputs : CurveIntegralElementsPointsPlaces → RationalPointProperties → LineField₂ → OperatorsAlongLine := by
  intro cl pts rs p _ Y Z W r hr E n _ _ _ _ _ _ π ρ cπ oπ cρ bρ ur P i hP x hx
  obtain ⟨X, l, -, tr, rg, on, D, φ, S, cD, -, mv, fS, uS, rφ, oφ⟩ := rs p Y Z W P i hP
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  have re : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  have ab : ∀ s : W.Ω ≃ₐ[W.F] W.Ω, ∀ a ∈ CoordinateIntegralClosure (Qb p) W.t, s a ∈ CoordinateIntegralClosure (Qb p) W.t := W.con.2.1.forall.2 fun e =>
    ((pts (Qb p) W.d W.Ω W.t W.tb).2.1 (W.π e).toRingEquiv (Z.pr e).toRingEquiv (action_fixes_parameter W e) (W.pr e)).1
  have rc : ∀ (s : W.Ω ≃ₐ[W.F] W.Ω) c, s (algebraMap (Qb p) _ c) = algebraMap _ _ (r s c) := W.con.2.1.forall.2 fun e => re e ▸ W.pr e
  have de : ∀ y s, s ∈ (W.De y).map W.π ↔ MovesPointTo₃ s (r s) y y := fun y s => ⟨by rintro ⟨e, m, rfl⟩; exact re e ▸ (W.de y e).1 m, fun k => by
    obtain ⟨e, rfl⟩ := W.con.2.1 s
    exact ⟨e, (W.de y e).2 (re e ▸ k), rfl⟩⟩
  have cr : Continuous r := (W.con.1.isClosedMap.isQuotientMap W.con.1 W.con.2.1).continuous_iff.2 (Z.con.2.2.congr fun e => (re e).symm)
  have : CompactSpace (W.Ω ≃ₐ[W.F] W.Ω) := W.con.2.1.compactSpace W.con.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 cD.isCompact
  have : CompactSpace (D.comap π) := isCompact_iff_compactSpace.1 (cD.preimage cπ).isCompact
  have uF := subset_adjoin ℚ_[p] S uS
  have := isAlgebraic_intermediateField_of_mem ev_holds₂ Y.odd tr uF
  have gn : isFiniteGeneratingSet X (adjoin ℚ_[p] S) S := ⟨fS, fun z => ⟨fun m => ⟨⟨z, m⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩⟩
  have fg : (⊤ : IntermediateField ℚ_[p] (adjoin ℚ_[p] S)).FG := fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_of_finite fS))
  have fφ : ∀ s, φ s ∈ X.PointwiseFixingSubgroup S := fun s => rφ.le ⟨s, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : D →* (X.Ω ≃ₐ[adjoin ℚ_[p] S] X.Ω), ∀ s, (κ s).restrictScalars ℚ_[p] = φ s :=
    ⟨(fixingSubgroupEquiv _).toMonoidHom.comp (φ.codRestrict _ fun s => (Fx_adjoin_eq S).ge (fφ s)), fun _ => rfl⟩
  have kz : ∀ s z, κ s z = φ s z := fun s => AlgEquiv.congr_fun (hκ s)
  have cκ : Continuous κ := continuous_of_continuousAt_one κ fun U m => by
    rw [map_one] at m
    obtain ⟨T, f, m⟩ := mem_nhds_one_iff_finite_fixing.1 m
    exact mem_map.2 (mem_of_superset ((biInter_mem f).2 fun z _ => (oφ z).mem_nhds (by simp)) fun s a => m _ fun z b => (kz s z).trans (Set.mem_iInter₂.1 a z b))
  have sκ : κ.range = ⊤ := top_unique fun g _ => by
    obtain ⟨s, e⟩ := rφ.ge ((mem_fixing_iff_exists_restrictScalars_eq gn).2 ⟨g, rfl⟩)
    exact ⟨s, AlgEquiv.restrictScalars_injective ℚ_[p] ((hκ s).trans e)⟩
  let θ : D.comap π →* D := π.subgroupComap D
  have oψ : IsOpenMap (κ.comp θ) := (lineOperator_hasOpenSymplecticImage κ cκ (by rw [sκ]; exact isOpen_univ)).comp ((lineOperator_hasOpenSymplecticImage π cπ oπ).restrictPreimage D)
  have rs : ∀ s, X.res (φ s) = r s := fun s => AlgEquiv.ext fun c => X.c.injective (by
    have := mv s (algebraMap _ _ c) (algebraMap _ _ (r s c)) (rc s c).symm
    rw [l.commutes, l.commutes] at this
    exact (c_res_eq_apply_c _ c).trans this.symm)
  have lv : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ a, l a ∈ V := fun V v a => (rg _).1 ⟨a, rfl⟩ V v
  have key : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ y : RationalPoints₂ (Qb p) W.t, (∀ a, y a = X.ev V (l a)) → ∀ s : D, φ s • V = V ↔ s.1 ∈ (W.De y).map W.π := fun V v y hy s => by
    have ev : ∀ a b : CoordinateIntegralClosure (Qb p) W.t, b.1 = s.1 a → X.ev (φ s • V) (l b) = r s (y a) := fun a b h => by
      rw [mv s a b h, ev_smul_apply_eq_res_ev v.1 _ (lv V v a), rs, hy]
    rw [de]
    refine ⟨fun h a b k => by rw [← ev a b k, h, hy], fun h => (cl p X Y.odd _ tr).2.2 _ (smul_mem_pp_univ_of_apply_eq (mem_Fx_iff_forall_apply_eq.1 (fφ s) _ uS) v) _ v fun z hz => ?_⟩
    obtain ⟨b, rfl⟩ := (rg z).2 (((cl p X Y.odd _ tr).1 z).1 hz)
    have k : b.1 = s.1 (⟨_, ab s.1⁻¹ b b.2⟩ : CoordinateIntegralClosure (Qb p) W.t) := by simp
    exact iff_of_eq (congrArg (· = 0) ((ev _ b k).trans ((h _ b k).symm.trans (hy b))))
  have nv : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ y : RationalPoints₂ (Qb p) W.t, (∀ a, y a = X.ev V (l a)) → ∀ R, EventuallyMatrixRelation {e | ∀ z, κ.comp θ e z ∈ V ↔ z ∈ V}
      (fun e => X.res ((κ.comp θ e).restrictScalars ℚ_[p])) (ρ.comp (D.comap π).subtype) R ↔ EventuallyMatrixRelation (π ⁻¹' (W.De y).map W.π) (r ∘ π) ρ R := fun V v y hy => by
    refine nv_comp_subtype_iff _ (((W.De y).map W.π).comap π) (r.comp π) ρ (cr.comp cπ) (fun e a b => ur e ⟨y, ?_⟩) (fun U m => ?_) (fun e => ?_) fun e => (congrArg X.res (hκ _)).trans (rs _)
    · have := (de y _).1 a
      rwa [show r (π e) = 1 from b] at this
    · have := oψ.image_mem_nhds m
      rw [map_one] at this
      obtain ⟨T, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ this
      obtain ⟨O, k⟩ := ((ev_holds₂ p X Y.odd).1 V v.1).2.2.2 _ (fS.union f)
      filter_upwards [O.isOpen.mem_nhds O.one_mem] with σ a
      obtain ⟨s, hs, b, c⟩ := k σ a
      obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq gn).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
      obtain ⟨e, q, rfl⟩ := m g (Fx_le_Fx_of_subset Set.subset_union_right hs)
      rw [MonoidHom.comp_apply, hκ] at b c
      exact ⟨e, q, (key V v y hy _).1 b, (rs (θ e)).symm.trans c⟩
    · refine Iff.trans ?_ (key V v y hy (θ e))
      rw [smul_valuationSubring_eq_iff₂, ← hκ]; rfl
  obtain ⟨V, v, hV⟩ := on x hx
  obtain ⟨Θ, a, b, k⟩ := operatorCompared_decomposition_groups SurfaceGroupOuterActions.wh_holds₂ Y.odd fg (trdeg_eq_one_of_isAlgebraic _) (finite_image_comap_fiber Y.odd fg (fun h => tr (IsAlgebraic.inv_iff.1 h)) 0) (κ.comp θ) (ρ.comp (D.comap π).subtype)
    (cκ.comp ((cπ.comp continuous_subtype_val).subtype_mk _)) oψ.isOpen_range (cρ.comp continuous_subtype_val) (fun e => bρ e) (fun U w u e h => by
      have u := lv U ((comap_notMem_poles_iff uF tr w).1 u)
      refine ur e ⟨placeEvaluationPoint l w u, fun a b k => ?_⟩
      have := h _ (u a)
      rw [MonoidHom.comp_apply, kz, ← mv (θ e) a b k, ← ev_eq_zero_iff_valuation_lt_one w (sub_mem (u b) (u a)), place_ev_sub w (u b) (u a)] at this
      exact sub_eq_zero.1 this) v.1 ((comap_notMem_poles_iff uF tr v.1).2 v)
  refine ⟨Θ, (nv V v x hV _).1 a, fun w Q h => (nv V v x hV _).1 (b w Q h), ?_⟩
  rintro _ ⟨y, hy, rfl⟩ Ξ h Φ c
  obtain ⟨U, u, hU⟩ := on y hy
  exact k _ ⟨U, u.1, (comap_notMem_poles_iff uF tr u.1).2 u, rfl⟩ Ξ ((nv U u y hU _).2 h) Φ fun T η f g => c T η f fun A hA => g A fun e => hA e
end ProPGrothendieck.SurfaceActionLimitTower.M
