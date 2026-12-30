import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Quotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Weights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion IntermediateField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {X : ClosedCurveField p} {D : Subgroup Z.E} (ψ : D →* X.Au)
def decompositionKernel : Subgroup D := actionProjectionKernel Z D ⊓ ψ.ker
instance decompositionKernel_normal : (decompositionKernel ψ).Normal := by unfold decompositionKernel; infer_instance
theorem isClosed_decompositionKernel (o : ∀ z, IsOpen {e | ψ e z = z}) : IsClosed (decompositionKernel ψ : Set D) := by
  refine (isClosed_actionProjectionKernel Z D).inter ?_
  have : (ψ.ker : Set D) = ⋂ z : X.Ω, ((MulAction.stabilizer X.Au z).comap ψ : Subgroup D) := by
    ext e
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, AlgEquiv.ext_iff]
    rfl
  exact this ▸ isClosed_iInter fun z => Subgroup.isClosed_of_isOpen _ (o z)
theorem eq_one_of_conj_action_eq_one (q : Y.Q) (h : Z.κ (Z.j q) = 1) : q = 1 := by
  rw [kappa_j_eq_mulAut_conj] at h
  refine (NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 q fun s => ?_
  have h2 : q * s * q⁻¹ = s := DFunLike.congr_fun h s
  rw [mul_inv_eq_iff_eq_mul] at h2; exact h2.symm
def decompositionQuotientAction (c : IsClosed (D : Set Z.E)) (m : ∀ q, Z.j q ∈ D) (o : ∀ z, IsOpen {e | ψ e z = z}) : Ac Y :=
  haveI : CompactSpace D := isCompact_iff_compactSpace.1 c.isCompact
  haveI : IsClosed (decompositionKernel ψ : Set D) := isClosed_decompositionKernel ψ o
  { E := D ⧸ decompositionKernel ψ
    e6 := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ (isClosed_decompositionKernel ψ o)
    j := (QuotientGroup.mk' _).comp (Z.j.codRestrict D m)
    κ := QuotientGroup.lift _ (Z.κ.comp D.subtype) fun _ h => h.1.1
    pr := QuotientGroup.lift _ (Z.pr.comp D.subtype) fun _ h => h.1.2
    con := ⟨continuous_quot_mk.comp (Z.con.1.subtype_mk _), (injective_iff_map_eq_one _).2 fun q h => eq_one_of_conj_action_eq_one (Z := Z) q ((QuotientGroup.eq_one_iff _).1 h).1.1,
      Continuous.quotient_lift (Z.con.2.2.comp continuous_subtype_val) _⟩
    inn := by
      rintro ⟨e⟩ q
      exact ⟨congrArg (QuotientGroup.mk' (decompositionKernel ψ)) (Subtype.ext (Z.inn e q).1 : (⟨_, m _⟩ : D) = e * ⟨_, m q⟩ * e⁻¹), (Z.inn e q).2⟩ }
theorem exists_quotient_action_of_closed_subgroup (c : IsClosed (D : Set Z.E)) (m : ∀ q, Z.j q ∈ D) (o : ∀ z, IsOpen {e | ψ e z = z}) :
    ∃ (Z' : Ac Y) (φ : D →* Z'.E) (π : Z'.E →* X.Au), Continuous φ ∧ Function.Surjective φ ∧ (∀ q, φ ⟨_, m q⟩ = Z'.j q) ∧ (∀ z, IsOpen {e | π e z = z}) ∧
      ∀ e, π (φ e) = ψ e ∧ (Z'.pr (φ e) = Z.pr e ∧ Z'.κ (φ e) = Z.κ e) ∧ (Z.κ e = 1 → Z.pr e = 1 → ψ e = 1 → φ e = 1) :=
  ⟨decompositionQuotientAction ψ c m o, QuotientGroup.mk' (decompositionKernel ψ), QuotientGroup.lift _ ψ fun _ h => h.2, continuous_quot_mk, QuotientGroup.mk'_surjective _, fun _ => rfl,
    fun z => (QuotientGroup.isQuotientMap_mk (decompositionKernel ψ)).isOpen_preimage.1 (o z), fun e => ⟨rfl, ⟨rfl, rfl⟩, fun a b d => (QuotientGroup.eq_one_iff e).2 ⟨⟨a, b⟩, d⟩⟩⟩
theorem smul_mem_pp_univ_of_apply_eq {u : X.Ω} {V : X.ValuationRings} {s : X.Au} (h : s u = u) (v : V ∈ X.PP u Set.univ) : s • V ∈ X.PP u Set.univ :=
  ⟨Pl_smul_valuationSubring v.1 s, h ▸ apply_mem_smul_valuationSubring_iff.2 v.2.1, trivial⟩
def affineCurveExtension (π : Z.E →* X.Au) {S : Set X.Ω} {u : X.Ω} (f : S.Finite) (m : u ∈ S) (t : Transcendental (Qb p) u) (r : π.range = X.PointwiseFixingSubgroup S) (j : ∀ q, π (Z.j q) = 1) (a : ∀ e, X.res (π e) = Z.pr e)
    (o : ∀ z, IsOpen {e | π e z = z}) (k : ∀ e, Z.κ e = 1 → π e = 1 → e = 1) (n : ∀ V ∈ X.PP u Set.univ, ∀ e, π e • V = V → Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q) : UnramifiedBaseExtension Z where
  X := X
  S := S
  π := π
  D := (fun W : X.ValuationRings => W.comap (algebraMap (adjoin (Qb p) S) X.Ω)) '' X.PP u⁻¹ {0}
  P := X.PP u Set.univ
  fin := ⟨f, finite_comap_image_places_over_point ev_holds₂ Y.odd f (fun h => t (IsAlgebraic.inv_iff.1 h)) 0, fun h => t (by
    obtain ⟨c, rfl⟩ := mem_bot.1 (h ▸ subset_adjoin (Qb p) S m)
    exact isAlgebraic_algebraMap c)⟩
  rng := by
    refine ⟨r, le_antisymm (fun e h => ?_) (by rintro _ ⟨q, rfl⟩; exact j q), MonoidHom.ext fun e => (a e).symm⟩
    have h1 : π e = 1 := h
    obtain ⟨V, v⟩ := PP_singleton_nonempty t 0
    obtain ⟨q, hq⟩ := n V ⟨v.1, v.2.1, trivial⟩ e (by rw [h1, one_smul]) (by rw [← a, h1, map_one])
    exact ⟨q, inv_mul_eq_one.1 (k _ (by simp [kappa_j_eq_mulAut_conj, hq]) (by simp [h1, j]))⟩
  con := o
  plc V := by
    refine ⟨⟨fun v => ⟨v.1, fun ⟨U, w, e⟩ => ?_⟩, fun v => ⟨v.1, by_contra fun h => v.2 ⟨V, ⟨v.1, inv_mem_and_ev_inv_eq_zero_of_notMem v.1 h⟩, rfl⟩, trivial⟩⟩, fun v e => smul_mem_pp_univ_of_apply_eq (mem_Fx_iff_forall_apply_eq.1 (r.le ⟨e, rfl⟩) u m) v⟩
    have h : u ∈ U := (SetLike.ext_iff.1 e ⟨u, subset_adjoin (Qb p) S m⟩).2 v.2.1
    rcases Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2) with z | z
    · exact t (inv_eq_zero.1 z ▸ isAlgebraic_zero)
    · exact z (by rwa [inv_inv])
  unr V v s h e := by
    obtain ⟨g, rfl⟩ := r.ge (Fx_le_Fx_of_subset Set.subset_union_left h)
    obtain ⟨q, hq⟩ := n V v g e (a g ▸ res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset Set.subset_union_right h))
    exact ⟨(Z.j q)⁻¹ * g, by simp [j], by simp [kappa_j_eq_mulAut_conj, hq]⟩
def placeEvaluationPoint {A : Type} [CommRing A] [Algebra (Qb p) A] (l : A →ₐ[Qb p] X.Ω) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : ∀ a, l a ∈ V) : A →ₐ[Qb p] Qb p where
  toRingHom := (placeValueRingHom v).comp (l.toRingHom.codRestrict V h)
  commutes' c := (congrArg (X.ev V) (l.commutes c)).trans (placeValue_const v c)
theorem action_fixes_parameter (W : HigherBaseExtension Z) (e : Z.E) (i) : W.π e (W.t i) = W.t i := by
  obtain ⟨f, h⟩ : W.t i ∈ (algebraMap W.F W.Ω).fieldRange := W.gen ▸ Subfield.subset_closure (.inl (.inl ⟨i, rfl⟩))
  exact h ▸ (W.π e).commutes f
theorem restriction_of_inputs (cl : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) u, p ≠ 2 → Transcendental (Qb p) u → ∀ V ∈ X.PP u Set.univ, ∀ U ∈ X.PP u Set.univ,
    (∀ z, (∀ W ∈ X.PP u Set.univ, z ∈ W) → X.ev V z = X.ev U z) → V = U) (pts : RationalPointProperties) (lod : DecompositionGroupConj) (gm : CommonOpenPartGerm) (rs : LineField₂) : RestrictionToLine₂ := by
  intro p _ Y Z W P i hP
  obtain ⟨X, l, kl, tr, rg, on, D, φ, S, cD, -, mv, fS, uS, rφ, oφ⟩ := rs p Y Z W P i hP
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  have ab : ∀ e, ∀ a ∈ CoordinateIntegralClosure (Qb p) W.t, W.π e a ∈ CoordinateIntegralClosure (Qb p) W.t := fun e =>
    ((pts (Qb p) W.d W.Ω W.t W.tb).2.1 (W.π e).toRingEquiv (Z.pr e).toRingEquiv (action_fixes_parameter W e) (W.pr e)).1
  let B := D.comap W.π
  let θ : B →* D := W.π.subgroupComap D
  let ψ : B →* X.Au := φ.comp θ
  have j1 : ∀ q, W.π (Z.j q) = 1 := fun q => W.con.2.2.ge ⟨q, rfl⟩
  have m : ∀ q, Z.j q ∈ B := fun q => Subgroup.mem_comap.2 (j1 q ▸ D.one_mem)
  have cB : IsClosed (B : Set Z.E) := cD.preimage W.con.1
  have mψ : ∀ (e : B) (a b : CoordinateIntegralClosure (Qb p) W.t), b.1 = W.π e a → l b = ψ e (l a) := fun e => mv (θ e)
  have rψ : ∀ e, X.res (ψ e) = Z.pr e := fun e => AlgEquiv.ext fun c => X.c.injective (by
    have := mψ e (algebraMap _ _ c) (algebraMap _ _ (Z.pr e c)) (W.pr e c).symm
    rw [l.commutes, l.commutes] at this
    exact (c_res_eq_apply_c _ c).trans this.symm)
  have fψ : ∀ e, ψ e ∈ X.PointwiseFixingSubgroup S := fun e => rφ.le ⟨θ e, rfl⟩
  have lv : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ a, l a ∈ V := fun V v a => (rg _).1 ⟨a, rfl⟩ V v
  obtain ⟨V₀, v₀⟩ := PP_singleton_nonempty tr 0
  have : Nonempty (RationalPoints₂ (Qb p) W.t) := ⟨placeEvaluationPoint l v₀.1 (lv V₀ ⟨v₀.1, v₀.2.1, trivial⟩)⟩
  have : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∃ y : RationalPoints₂ (Qb p) W.t, ∀ a, y a = X.ev V (l a) := fun V v => ⟨placeEvaluationPoint l v.1 (lv V v), fun _ => rfl⟩
  choose! x hx using this
  have key : ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ e : B, e.1 ∈ W.De (x V) ↔ ψ e • V = V := fun V v e => by
    have ev : ∀ a b : CoordinateIntegralClosure (Qb p) W.t, b.1 = W.π e a → X.ev (ψ e • V) (l b) = Z.pr e (x V a) := fun a b h => by
      rw [mψ e a b h, ev_smul_apply_eq_res_ev v.1 _ (lv V v a), rψ, hx V v]
    rw [W.de]
    refine ⟨fun h => cl p X _ Y.odd tr _ (smul_mem_pp_univ_of_apply_eq (mem_Fx_iff_forall_apply_eq.1 (fψ e) _ uS) v) _ v fun z hz => ?_, fun h a b k => by rw [← ev a b k, h, hx V v]⟩
    obtain ⟨b, rfl⟩ := (rg z).2 hz
    have k : b.1 = W.π e (⟨_, ab e.1⁻¹ b b.2⟩ : CoordinateIntegralClosure (Qb p) W.t) := by simp
    exact (ev _ b k).trans ((h _ b k).symm.trans (hx V v b))
  obtain ⟨Z', ρ, π, cρ, sρ, jρ, oπ, h⟩ := exists_quotient_action_of_closed_subgroup ψ cB m fun z => (oφ z).preimage (show Continuous θ from (W.con.1.comp continuous_subtype_val).subtype_mk _)
  let W' : UnramifiedBaseExtension Z' := affineCurveExtension π fS uS tr
    (le_antisymm (by rintro _ ⟨e, rfl⟩; obtain ⟨e, rfl⟩ := sρ e; exact (h e).1 ▸ fψ e) fun s hs => by
      obtain ⟨⟨g, hg⟩, rfl⟩ := rφ.ge hs
      obtain ⟨e, rfl⟩ := W.con.2.1 g
      exact ⟨ρ ⟨e, hg⟩, (h _).1⟩)
    (fun q => by rw [← jρ, (h _).1]; exact (congrArg φ (Subtype.ext (j1 q))).trans φ.map_one)
    (sρ.forall.2 fun e => by rw [(h e).1, (h e).2.1.1, rψ]) oπ
    (sρ.forall.2 fun e a b => by
      rw [(h e).1] at b
      exact (h e).2.2 ((h e).2.1.2 ▸ a) (by rw [← rψ, b, map_one]) b)
    fun V v => sρ.forall.2 fun e a b => by
      rw [(h e).2.1.2]
      exact W.unr (x V) e ((key V v e).2 ((h e).1 ▸ a)) ((h e).2.1.1 ▸ b)
  refine ⟨Z', W', l, x, uS, tr, rfl, rg, Set.Subset.antisymm ?_ fun y hy => ?_, fun V v => ⟨hx V v, ?_⟩⟩
  · rintro _ ⟨V, v, rfl⟩ a ha
    rw [hx V v, show l a = 0 from kl.ge ha]
    exact place_ev_zero (X := X) v.1
  · obtain ⟨V, v, k⟩ := on y hy
    exact ⟨V, v, AlgHom.ext fun a => (hx V v a).trans (k a).symm⟩
  · have kk : ∀ e : B, e.1 ∈ W.De (x V) ↔ ρ e ∈ W'.De V := fun e => (key V v e).trans (by rw [← (h e).1]; rfl)
    refine gm p Y Z _ (lod p Y Z W (x V)).1 Z' _ B ρ (decompositionLocalConj_of_ev ev_holds₂ p Y Z' W' V v).1 cB cρ (fun q => ⟨⟨_, m q⟩, rfl, jρ q⟩) (fun e => (h e).2.1) (sρ.forall.2 fun e k => ⟨e, (kk e).2 k, rfl⟩) fun e => (kk e).1
end ProPGrothendieck.SurfaceActionLimitTower.M
