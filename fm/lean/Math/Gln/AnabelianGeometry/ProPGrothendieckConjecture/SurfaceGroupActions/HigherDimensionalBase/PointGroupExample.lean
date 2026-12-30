import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem exists_fibre_product_pullback {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Group H] (π : Z.E →* H) (ρ : G →* H)
    (c : IsClosed {x : Z.E × G | π x.1 = ρ x.2}) (k : π.ker = Z.j.range) : ∃ (Z' : Ac Y) (f : Z'.E →* Z.E) (π' : Z'.E →* G), Continuous f ∧ Continuous π' ∧ π'.ker = Z'.j.range ∧
      (∀ e s, π e = ρ s → ∃ x, f x = e ∧ π' x = s) ∧ ∀ e, π (f e) = ρ (π' e) ∧ Z'.pr e = Z.pr (f e) ∧ Z'.κ e = Z.κ (f e) := by
  let D : Subgroup (Z.E × G) := (π.comp (MonoidHom.fst _ _)).eqLocus (ρ.comp (MonoidHom.snd _ _))
  have : CompactSpace D := isCompact_iff_compactSpace.1 c.isCompact
  let f : D →* Z.E := (MonoidHom.fst _ _).comp D.subtype
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  let j : Y.Q →* D := (Z.j.prod 1).codRestrict D fun q => (k.ge ⟨q, rfl⟩ : π (Z.j q) = 1).trans ρ.map_one.symm
  refine ⟨{ E := D, j := j, κ := Z.κ.comp f, pr := Z.pr.comp f
            con := ⟨(Z.con.1.prodMk continuous_const).subtype_mk _, fun a b h => Z.con.2.1 (congrArg f h), Z.con.2.2.comp cf⟩
            inn := fun e q => ⟨Subtype.ext (Prod.ext (Z.inn _ q).1 ?_), (Z.inn 1 q).2⟩ }, f, (MonoidHom.snd _ _).comp D.subtype, cf,
    continuous_snd.comp continuous_subtype_val, Subgroup.ext fun e => ⟨fun h => ?_, ?_⟩, fun e s h => ⟨⟨(e, s), h⟩, rfl, rfl⟩, fun e => ⟨e.2, rfl, rfl⟩⟩
  · show (1 : G) = e.1.2 * 1 * e.1.2⁻¹
    simp
  · have h' : e.1.2 = 1 := h
    obtain ⟨q, hq⟩ := k.le (show π e.1.1 = 1 from (show π e.1.1 = ρ e.1.2 from e.2).trans (by rw [h', map_one]))
    exact ⟨q, Subtype.ext (Prod.ext hq h'.symm)⟩
  · rintro ⟨q, rfl⟩
    rfl
variable {Z' : Ac Y} {f : Z'.E →* Z.E} (c : Continuous f) (h : ∀ e, Z'.pr e = Z.pr (f e) ∧ Z'.κ e = Z.κ (f e)) {A : Subgroup Z.E} {A' : Subgroup Z'.E} (m : ∀ e ∈ A', f e ∈ A)
include h m in
theorem pointGroup_cq_transfer : IsPotentiallyCurveAction Z A → IsPotentiallyCurveAction Z' A' := by
  rintro ⟨k, d, Ω, i1, i2, i3, M, θ, g, h1, h2, h3, h4, h5⟩
  refine ⟨k, d, Ω, i1, i2, i3, M, θ, g, h1, h2, h3, h4, fun s σ c a r => h5 s σ c a ?_⟩
  obtain ⟨e, b, u, v⟩ := r
  rw [(h e).1] at u
  rw [(h e).2] at v
  exact ⟨f e, m e b, u, v⟩
include c h m in
theorem pointGroup_we_transfer (w : Z.HasWeightsZeroOne₂ A) : Z'.HasWeightsZeroOne₂ A' := fun O l hl => by
  have : ∀ k, Z.WeightHomSpan₂ A O k ≤ Z'.WeightHomSpan₂ A' O k := fun k => Submodule.span_mono fun l ⟨a, U, b⟩ => ⟨a, U.comap f c, fun e x y => by
    beta_reduce
    rw [(h e).1, (h e).2]
    exact b _ (m e x) y⟩
  exact sup_le_sup (this 0) (this 1) (w O l hl)
include c h in
theorem ns_top_of_surjective (s : Function.Surjective f) (n : Z.HasNoStableCyclicClass A) : Z'.HasNoStableCyclicClass ⊤ := fun x a ⟨U, b⟩ => n x a ⟨⟨U.toSubgroup.map f, SurfaceGroupOuterActions.C.isOpenMap_of_surjective_continuous s c _ U.isOpen⟩, by
  rintro _ - ⟨e, u, rfl⟩
  rw [← (h e).2]
  exact b e trivial u⟩
include h in
theorem oq_of_surjective (s : Function.Surjective f) : Z.HasOpenImage₂ → Z'.HasOpenImage₂ := fun ⟨N, o⟩ => ⟨N, fun u v a b => by
  obtain ⟨e, k, l⟩ := o u v a b
  obtain ⟨e, rfl⟩ := s e
  exact ⟨e, (h e).1.trans k, (h e).2 ▸ l⟩⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {X : ClosedCurveField p} {π : Z.E →* X.Au} {T : BranchedGaloisCover X.Ω Y.Q} {Φ : Z.E →* RingAut T.KK} (ta : Z.ActsOnTowerOverBase π T Φ)
include ta
theorem isLocallyConstant_action_apply (z : X.Ω) : IsLocallyConstant fun e => π e z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun a => e⁻¹ * a) ⁻¹' _, (ta.2.2.2.1 (algebraMap _ _ z)).preimage (by fun_prop), by simp, fun a ha => ?_⟩
  have : π e (π (e⁻¹ * a) z) = π e z := congrArg _ ((algebraMap _ T.KK).injective (((ta.2.1 _).1 z).symm.trans ha))
  rwa [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at this
theorem lo_comap_stabilizer_of_place {t : X.Ω} (r : π.range = X.PointwiseFixingSubgroup {t}) {V : X.ValuationRings} (pl : IsPlaceTrivialOnConstants ℚ_[p] V) (u : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ Z.κ e = 1) :
    Z.Lo ((MulAction.stabilizer X.Au V).comap π) := by
  have pr : ∀ e, Z.pr e = X.res (π e) := DFunLike.congr_fun ta.2.2.2.2.2
  refine ⟨?_, fun e he => ?_, ?_, fun e he h1 => ?_⟩
  · have : ((MulAction.stabilizer X.Au V).comap π : Set Z.E) = ⋂ z, (fun e => π e z) ⁻¹' {y | y ∈ V ↔ z ∈ V} :=
      Set.ext fun e => by
        rw [Set.mem_iInter]
        exact smul_valuationSubring_eq_iff₂
    rw [this]
    exact isClosed_iInter fun z => ⟨isLocallyConstant_action_apply ta z _ᶜ⟩
  · show π e • V = V
    rw [show π e = 1 from ta.2.2.2.2.1.ge he, one_smul]
  · obtain ⟨U, hU⟩ := ((ev_holds₂ p X Y.odd).1 V pl).2.2.2 {t} (Set.finite_singleton t)
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun σ hσ => ?_) U.isOpen
    obtain ⟨s, hs, h1, h2⟩ := hU σ hσ
    obtain ⟨e, rfl⟩ := r.ge hs
    exact ⟨e, h1, (pr e).trans h2⟩
  · obtain ⟨e', h3, h4⟩ := u _ (mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (r.le ⟨e, rfl⟩), res_eq_one_iff_mem_Fx_Cs.1 (pr e ▸ h1)⟩) he
    obtain ⟨q, hq⟩ := ta.2.2.2.2.1.le (show e * e'⁻¹ ∈ π.ker by simp [MonoidHom.mem_ker, h3])
    refine ⟨q, ?_⟩
    rw [← kappa_j_eq_mulAut_conj Z, hq]; simp [h4]
theorem exists_place_cf_comap_stabilizer {t : X.Ω} (tt : Transcendental (Qb p) t) {C : Set (Qb p)} (hC : C.Finite) : ∃ V ∈ X.PP t Cᶜ, Z.ExistsTowerActedOn ((MulAction.stabilizer X.Au V).comap π) := by
  obtain ⟨x, B, x1, -, -, -, x2⟩ := weightCriterion_dg_holds X.Ω _ Y.g ∅ ta.1.1 Set.finite_empty
  have E := openImage_eo_holds p Y X.Ω T ta.1 x B ⟨x1, fun P u n l z m => (x2 P u n l).2.2 z m⟩
  have e1 := (eventually_all_finset B).2 fun u _ => eventually_cofinite_mem_of_mem_PP tt u
  have e2 := (eventually_all_finset B).2 fun u _ => (eventually_all_finset B).2 fun v _ => eventually_cofinite_mem_of_mem_PP tt (u - v)⁻¹
  obtain ⟨z, k1, k2, k3⟩ := (e1.and (e2.and hC.compl_mem_cofinite)).exists
  obtain ⟨V, m⟩ := PP_singleton_nonempty tt z
  refine ⟨V, PP_mono (Set.singleton_subset_iff.2 k3) m, openImage_gc_holds p Y Z X π T Φ ta x x.2 B V E m.1 (fun u n => k1 u n V m) fun u n w o q => ?_⟩
  have := (ev_eq_zero_iff_valuation_lt_one m.1 (sub_mem (k1 u n V m) (k1 w o V m))).1 (by rw [place_ev_sub m.1 (k1 u n V m) (k1 w o V m), q, sub_self])
  exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 this).elim sub_eq_zero.1 fun j => (j (k2 u n w o V m)).elim
end
theorem exists_subgroup_mem_iff_kq {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {R : Subalgebra K Ω} (l : ∀ z ∈ R, z ∈ F) (m : Ideal (integralClosure R Ω)) :
    ∃ S : Subgroup (Ω ≃ₐ[F] Ω), ∀ s, s ∈ S ↔ StabilisesPoint m s := by
  refine ⟨⟨⟨⟨{s | StabilisesPoint m s}, fun {a b} u v y z e => ?_⟩, fun y z e => by rw [show z = y from Subtype.ext e]⟩, fun {a} u y z e => (u z y (by rw [e]; simp)).symm⟩, fun _ => .rfl⟩
  have : IsIntegral R (b y) := IsIntegral.map (R := R) { (b : Ω →+* Ω) with commutes' := fun c => b.commutes ⟨c, l c c.2⟩ : Ω →ₐ[R] Ω } y.2
  exact (u ⟨_, this⟩ z e).trans (v y ⟨_, this⟩ rfl)
theorem higher_dimensional_base_of_punctured_line_times_affine : ActionPropertyDictionary → PuncturedLineTimesAffine → SurfaceActionLimitTower.HypothesesJointlySatisfiable := fun dx df p r d hp h2 hr hd H => by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, c.tr⟩
  obtain ⟨Y, Z, π, T, Φ, hg, ta, rg, oq, ur⟩ := openImage_fm_holds p X h2 t r ht hr
  obtain ⟨Ω, _, _, _, i, A, F, ρ, hF, al, td, rr, ir, v, vv, hv⟩ := df p X h2 t (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p])) d ht hd
  rw [show algebraMap ℚ_[p] (Qb p) '' (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p]) : Finset _) = Set.range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p) by
    simp [← Set.range_comp, Function.comp_def]] at vv
  have : IsGalois F Ω := isGalois_of_isAlgClosed_charZero F Ω
  have cl : IsClosed {x : Z.E × (Ω ≃ₐ[F] Ω) | π x.1 = ρ x.2} := by
    have : {x : Z.E × (Ω ≃ₐ[F] Ω) | π x.1 = ρ x.2} = ⋂ z, (fun x => (π x.1 z, x.2 (i z))) ⁻¹' {y | i y.1 = y.2} := Set.ext fun x => by
      simp [AlgEquiv.ext_iff, ← ir, (show Function.Injective i from i.injective).eq_iff]
    rw [this]
    exact isClosed_iInter fun z => ⟨((isLocallyConstant_action_apply ta z).comp_continuous continuous_fst).prodMk ((isLocallyConstant_algEquiv_apply (i z)).comp_continuous continuous_snd) _ᶜ⟩
  obtain ⟨Z', f, π', cf, cπ, kπ, li, h⟩ := exists_fibre_product_pullback π ρ cl ta.2.2.2.2.1
  have h' := fun e => (h e).2
  have sf : Function.Surjective f := fun e => by
    obtain ⟨s, k⟩ := rr.ge (rg.le ⟨e, rfl⟩)
    exact (li e s k.symm).imp fun _ => And.left
  obtain ⟨V, pV, cV⟩ := exists_place_cf_comap_stabilizer ta ht (Set.finite_range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p))
  have lo := lo_comap_stabilizer_of_place ta rg pV.1 (ur V pV)
  obtain ⟨we, ns, -⟩ := weightCriterion_cw_holds p Y Z _ lo cV
  obtain ⟨m, mm, rfl⟩ := vv.ge pV
  obtain ⟨S, hS⟩ := exists_subgroup_mem_iff_kq (F := F) (fun z k => hF ▸ IntermediateField.algebra_adjoin_le_adjoin _ _ k) m
  have mA : ∀ e ∈ S.comap π', f e ∈ (MulAction.stabilizer X.Au (v m)).comap π := fun e k => (congrArg (· • v m) (h e).1).trans ((hv m mm _).1 ((hS _).1 k))
  let _ : Algebra (Qb p) Ω := ((i : X.Ω →+* Ω).comp X.c).toAlgebra
  obtain ⟨d1, d2, d3, d4, d5⟩ := dx.1 p Y Z' (S.comap π') ℚ_[p] Ω F _ m π' (fun a => (i.commutes a).symm.trans (congrArg i (IsScalarTower.algebraMap_apply _ (Qb p) _ a)))
    (fun e a => by
      show π' e (i (X.c a)) = i (X.c (Z'.pr e a))
      rw [← ir, ← (h e).1, (h e).2.1, ta.2.2.2.2.2, ← c_res_eq_apply_c]; rfl) fun e => (hS _).symm
  refine H p ℚ_[p] Ω Y.Q Z'.E F A _ Y.g Y.a Y.b Z'.j π' h2 hF rfl Y.sf Y.pro Z'.con.1 Z'.con.2.1 cπ (fun s => ?_) kπ (fun n nm s k => ?_) rfl hg td
    ⟨m, mm, d1.2 (pointGroup_cq_transfer h' mA ((dx.2 p Y Z _ lo).2 cV))⟩ ⟨m, mm, d2.2 (pointGroup_we_transfer cf h' mA we)⟩ (d5.2 (ns_top_of_surjective cf h' sf ns)) (d3.2 fun e => ?_) (d4.2 (oq_of_surjective h' sf oq))
  · obtain ⟨e, k⟩ := rg.ge (rr.le ⟨s, rfl⟩)
    exact (li e s k).imp fun _ => And.right
  · obtain ⟨e, a, b⟩ := ur _ (vv.le ⟨n, nm, rfl⟩) (ρ s) (mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (rr.le ⟨s, rfl⟩), (hv n nm s).2 k⟩)
      ((hv n nm s).1 fun y z e => ⟨fun u => by simpa using sub_mem u (k y z e), fun u => by simpa using add_mem (k y z e) u⟩)
    obtain ⟨x, rfl, rfl⟩ := li e s a
    exact ⟨x, rfl, fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← (Z'.inn x q).1, (h x).2.2, b]; rfl)⟩
  · have := openImage_hk_holds p Y Z X π T Φ ta (f e)
    rwa [Ac.H2, ← (h e).2.1, ← (h e).2.2] at this
end ProPGrothendieck.SurfaceActionLimitTower.M
