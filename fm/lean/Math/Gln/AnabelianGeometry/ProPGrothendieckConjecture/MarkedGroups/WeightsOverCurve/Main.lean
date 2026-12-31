import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOverCurve.NoFiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.NormaliserConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.FunctionFieldEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.IntegralElementsPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open scoped Pointwise
theorem Wq_pullback_of_Wg {p : ℕ} [Fact p.Prime] {K Ω Q E E' : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω}
    [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
    {R : Subalgebra K Ω} {m : Ideal (integralClosure R Ω)} {j : Q →* E'} {π : E' →* (Ω ≃ₐ[F] Ω)} {κ : E → Q → Q} {r : E → padicAbsGaloisGroup p} {S : Set E} (f : E' →* E) (c : Qb p →+* Ω)
    (cf : Continuous f) (ij : Function.Injective j) (i1 : ∀ e q, j (κ (f e) q) = e * j q * e⁻¹) (hc : ∀ z : ℚ_[p], algebraMap K Ω (algebraMap _ _ z) = c (algebraMap _ _ z))
    (pe : ∀ e z, π e (c z) = c (r (f e) z)) (de : ∀ e, SurfaceActionLimitTower.StabilisesPoint m (π e) → f e ∈ S) (H : HasWeightsZeroOneAlong p κ r S) : SurfaceActionLimitTower.HasHodgeTateWeightsZeroOne p j π m := by
  let _ : Algebra (Qb p) Ω := c.toAlgebra
  obtain ⟨ε, cc⟩ := exists_equiv_algebraicClosure (K := K) (Ω := Ω) hc
  replace cc : ∀ a, (ε a : Ω) = c a := cc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  have ch : ∀ e, cyclotomicCharacter Ω p (π e).toRingEquiv = padicCyclotomicChar (r (f e)) := fun e => CurvesBelowTowersStatements.chi_eq p c (r (f e)).toRingEquiv _ fun c => (pe e c).symm
  have cy : ∀ e a, (ε (r (f e) a) : Ω) = π e (ε a) := fun e a => by rw [cc, cc, pe]
  refine ⟨(algebraMap (Qb p) ℂ_[p]).comp ε.symm.toRingHom, fun z => (PadicComplex.norm_extends _ _).trans
    (SurfaceGroupOuterActions.C.norm_eq_spectralNorm_of_embedding ε.symm.toRingHom (fun x => ε.symm_apply_eq.2 (Subtype.ext ((hc x).trans (cc _).symm))) z), fun O φ cφ => Submodule.span_mono ?_ (H O φ cφ)⟩
  rintro ψ ⟨x, y, w, hw, k⟩
  obtain ⟨T, t1, t2, t3⟩ := mem_nhds_iff.1 k
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one t2 t3
  refine ⟨x, y, w, U.toOpenSubgroup.comap f cf, hw, fun e he l σ hσ hh u v huv => ?_⟩
  have : ⇑σ = (r (f e) • ·) := UniformSpace.Completion.ext hσ.continuous (galoisExtendCompletion_continuous _) fun a => by
    have := hh _ _ (cy e a)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
    exact this.symm.trans (padicAbsGalois_smul_coe _ a).symm
  rw [this, ch]
  exact t1 (hU he) (de e l) u v (ij (huv.trans (i1 e u).symm))
theorem exists_fibreProduct_extension {Q E G H : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] {j : Q →* E} (π : E →* H) (ρ : G →* H) (cj : Continuous j)
    (c : IsClosed {x : E × G | π x.1 = ρ x.2}) (k : π.ker = j.range) : ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
      (j' : Q →* E') (f : E' →* E) (π' : E' →* G), Continuous j' ∧ Continuous f ∧ Continuous π' ∧ π'.ker = j'.range ∧ (∀ q, f (j' q) = j q) ∧
      (∀ e s, π e = ρ s → ∃ x, f x = e ∧ π' x = s) ∧ ∀ e, π (f e) = ρ (π' e) := by
  let D : Subgroup (E × G) := (π.comp (MonoidHom.fst _ _)).eqLocus (ρ.comp (MonoidHom.snd _ _))
  refine ⟨D, _, _, inferInstance, isCompact_iff_compactSpace.1 c.isCompact, inferInstance, (j.prod 1).codRestrict D fun q => (k.ge ⟨q, rfl⟩ : π (j q) = 1).trans ρ.map_one.symm,
    (MonoidHom.fst _ _).comp D.subtype, (MonoidHom.snd _ _).comp D.subtype, (cj.prodMk continuous_const).subtype_mk _, continuous_fst.comp continuous_subtype_val,
    continuous_snd.comp continuous_subtype_val, Subgroup.ext fun e => ⟨fun h => ?_, ?_⟩, fun _ => rfl, fun e s h => ⟨⟨(e, s), h⟩, rfl, rfl⟩, fun e => e.2⟩
  · have h' : e.1.2 = 1 := h
    obtain ⟨q, hq⟩ := k.le (show π e.1.1 = 1 from (show π e.1.1 = ρ e.1.2 from e.2).trans (by rw [h', map_one]))
    exact ⟨q, Subtype.ext (Prod.ext hq h'.symm)⟩
  · rintro ⟨q, rfl⟩
    rfl
theorem existsMemberOneMark_holds : ExistsMemberOneMark := fun p r d hp h2 hr hd H => by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, c.tr⟩
  obtain ⟨Q, E, _, _, _, _, _, _, _, _, _, _, α, β, u, j, κ, π, N, pro, f1, cu, u1, cj, ij, hκ, op, ke, rg, mk, oq, ur⟩ :=
    inertiaAtGoodPlace_of_CP_QX_QE_QC_QO_QG SurfaceGroupOuterActions.K.onePunctureCurves_CP_holds puncturedCurveTower_holds goodReduction_QE_holds cappedTower_holds goodReduction_QO_holds goodReduction_inertia_inner_holds p X t r h2 ht hr
  have ht' : Transcendental ℚ_[p] t := fun h => ht (h.tower_top _)
  have al := isAlgebraic_adjoin_simple_of_transcendental ht
  have m := mem_adjoin_simple_self ℚ_[p] t
  have h1 : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add, X.dim]
  have fx : ∀ e, π e t = t := fun e => mem_Fx_singleton_iff.1 (rg.le ⟨e, rfl⟩)
  let ρ : E →* (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) := MonoidHom.mk' (fun e => { (π e).toRingEquiv with commutes' := apply_eq_self_on_adjoin_of_fixed (fx e) }) fun a b =>
    AlgEquiv.ext fun z => DFunLike.congr_fun (π.map_mul a b) z
  let w : Fin (2 * r) → X.Ω := fun i => (t - ((i : ℕ) + 1))⁻¹
  have cw : ∀ i : Fin (2 * r), X.c ((i : ℕ) + 1) = (i : ℕ) + 1 := fun i => by simp
  have tw : ∀ i, Transcendental (Qb p) (w i) := fun i h => ht (by
    simpa [← c_eq_algebraMap₂] using (IsAlgebraic.inv_iff.1 h).add (isAlgebraic_algebraMap (((i : ℕ) : Qb p) + 1)))
  have mw : ∀ i, w i ∈ ℚ_[p]⟮t⟯ := fun i => inv_mem (sub_mem m (add_mem (_root_.natCast_mem _ _) (one_mem _)))
  let D := (fun V : X.ValuationRings => V.comap (algebraMap ℚ_[p]⟮t⟯ X.Ω)) '' ({V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∉ V} ∪ ⋃ i, {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ w i ∉ V})
  have pp : ∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → V ∈ X.PP t (Set.range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p))ᶜ := by
    rintro V ⟨v, hD⟩
    have a : t ∈ V := by_contra fun a => hD ⟨V, .inl ⟨v, a⟩, rfl⟩
    have b : ∀ i, w i ∈ V := fun i => by_contra fun a => hD ⟨V, .inr (Set.mem_iUnion.2 ⟨i, v, a⟩), rfl⟩
    exact ⟨v, a, fun ⟨i, n⟩ => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((mem_and_ev_eq_iff_valuation_sub_c_lt_one v).1 ⟨a, n.symm⟩)).elim (fun o => ht (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap _)) fun o => o (cw i ▸ b i)⟩
  have cρ : Continuous ρ := continuous_of_continuousAt_one ρ fun U h => by
    rw [map_one, krullTopology_mem_nhds_one_iff] at h
    obtain ⟨L, d, h⟩ := h
    obtain ⟨S, rfl⟩ := L.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    exact Filter.mem_map.2 <| mem_of_superset ((eventually_all_finset S).2 fun z _ => (op z).mem_nhds (by simp))
      fun e k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 fun z l => k z l)
  have kρ : ρ.ker = j.range := Eq.trans (b := π.ker) (Subgroup.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm) ke
  have : IsGalois ℚ_[p]⟮t⟯ X.Ω := isGalois_of_isAlgClosed_charZero _ _
  have := SurfaceGroupOuterActions.C.totallyDisconnectedSpace_of_exact cj ij cρ kρ
  obtain ⟨ms, nc, V, γ, rs, oV, g1, g2, wg⟩ := weights_at_point_over_curve p ℚ_[p] X.Ω Q E _ D r α β j ρ u κ hκ h2 ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ m ht').1, algebraicClosure_adjoin_transcendental_eq_bot ht', al, by
      simp only [D, Set.image_union, Set.image_iUnion]
      exact (subsingleton_comap_image_poles ht fun _ => id).finite.union (Set.finite_iUnion fun i => (subsingleton_comap_image_poles (tw i) fun s h => by simpa [w] using h).finite)⟩ f1 pro cj ij cρ
    (fun s => by
      obtain ⟨e, k⟩ := rg.ge (mem_Fx_singleton_iff.2 (s.commutes ⟨t, m⟩) : s.restrictScalars ℚ_[p] ∈ _)
      exact ⟨e, AlgEquiv.ext fun z => (DFunLike.congr_fun k z :)⟩) kρ
    (fun V v s hs => by
      obtain ⟨e, k, l⟩ := ur V (pp V v) (s.restrictScalars ℚ_[p]) (mem_Fx_insert_Cs_iff.2 ⟨s.commutes ⟨t, m⟩, fun z => by
        have : V.valuation (s.restrictScalars ℚ_[p] (X.c z) - X.c z) < 1 := hs _ (c_mem_valuationSubring v.1 z)
        rwa [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff v.1, sub_eq_zero, ← X.c.injective.eq_iff, c_res_eq_apply_c] at this⟩) (smul_valuationSubring_eq_iff₂.2 (map_mem_iff_of_valuation_sub_lt_one V s hs))
      exact ⟨e, AlgEquiv.ext fun z => (DFunLike.congr_fun k z :), fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← hκ, l]; rfl)⟩) cu u1
    (fun e => (mk e).imp fun q k => by rw [← hκ, k, cyclotomicCharacter_eq_padicCyclotomicChar_res X (π e) (ρ e).toRingEquiv fun _ => rfl]) ⟨N, fun u v a b => by
      obtain ⟨e, k, l⟩ := oq u v a b
      exact ⟨e, κ e, (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 k) x (isAlgebraic_padic_iff_mem_Cs.1 hx), hκ e, l⟩⟩
  obtain ⟨Ω, _, _, _, i, A, F, θ, hF, aF, td, rr, ir, v, vv, hv⟩ := puncturedLineTimesAffine_of_inputs m_cl m_no p X h2 t (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p])) d ht hd
  rw [show algebraMap ℚ_[p] (Qb p) '' (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p]) : Finset _) = Set.range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p) by
    simp [← Set.range_comp, Function.comp_def]] at vv
  have : IsGalois F Ω := isGalois_of_isAlgClosed_charZero F Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have cl : IsClosed {x : E × (Ω ≃ₐ[F] Ω) | π x.1 = θ x.2} := by
    have : {x : E × (Ω ≃ₐ[F] Ω) | π x.1 = θ x.2} = ⋂ z, (fun x => (ρ x.1 z, x.2 (i z))) ⁻¹' {y | i y.1 = y.2} := Set.ext fun x => by
      simp [AlgEquiv.ext_iff, ← ir, (show Function.Injective i from i.injective).eq_iff, show ∀ e z, ρ e z = π e z from fun _ _ => rfl]
    rw [this]
    exact isClosed_iInter fun z => ⟨((isLocallyConstant_algEquiv_apply z).comp_continuous (cρ.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply (i z)).comp_continuous continuous_snd) _ᶜ⟩
  obtain ⟨E', _, _, _, _, _, j', f, π', cj', cf, cπ, kπ, fj, li, h⟩ := exists_fibreProduct_extension π θ cj cl ke
  have ij' : Function.Injective j' := fun a b e => ij (by rw [← fj, e, fj])
  have i1 : ∀ e q, j' (κ (f e) q) = e * j' q * e⁻¹ := fun e q => by
    obtain ⟨y, k⟩ := kπ.le (π'.normal_ker.conj_mem _ (kπ.ge ⟨q, rfl⟩) e)
    rw [← k, show κ (f e) q = y from ij (by rw [hκ, ← fj y, k, map_mul, map_mul, map_inv, fj])]
  have sf : Function.Surjective f := fun e => by
    obtain ⟨s, k⟩ := rr.ge (rg.le ⟨e, rfl⟩)
    exact (li e s k.symm).imp fun _ => And.left
  obtain ⟨n, mm, rfl⟩ := vv.ge (pp V oV)
  refine H p ℚ_[p] h2 Ω Q E' F A _ r 0 α β _ j' π' (fun _ => u.comp invMonoidHom) hF rfl ms pro cj' ij' cπ (fun s => ?_) kπ (fun n nm s k => ?_)
    (fun _ => ⟨cu.comp continuous_inv, by simp [u1], fun e => (mk (f e)).imp fun q k => ?_⟩) rfl rfl rfl td
    ⟨n, mm, Wq_pullback_of_Wg f ((i : X.Ω →+* Ω).comp γ) cf ij' i1 (fun z => (i.commutes z).symm.trans (congrArg i (g1 z))) (fun e z => ?_)
      (fun e k => by exact smul_valuationSubring_eq_iff₂.1 ((congrArg (· • v n) (h e)).trans ((hv n mm _).1 k))) wg⟩ fun y my cy U => ?_
  · obtain ⟨e, k⟩ := rg.ge (rr.le ⟨s, rfl⟩)
    exact (li e s k).imp fun _ => And.right
  · obtain ⟨e, a, b⟩ := ur _ (vv.le ⟨n, nm, rfl⟩) (θ s) (mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (rr.le ⟨s, rfl⟩), (hv n nm s).2 k⟩)
      ((hv n nm s).1 fun y z e => ⟨fun u => by simpa using sub_mem u (k y z e), fun u => by simpa using add_mem (k y z e) u⟩)
    obtain ⟨x, rfl, rfl⟩ := li e s a
    exact ⟨x, rfl, fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← i1, b]; rfl)⟩
  · have χ : cyclotomicCharacter Ω p (π' e).toRingEquiv = padicCyclotomicChar (X.res (π (f e))) :=
      CurvesBelowTowersStatements.chi_eq p ((i : X.Ω →+* Ω).comp X.c) (X.res (π (f e))).toRingEquiv _ fun z => (congrArg i (c_res_eq_apply_c _ z)).trans (h e ▸ ir _ _)
    rw [← i1, χ, map_inv, k]
    simp [mul_assoc]
  · show π' e (i (γ z)) = i (γ (rs (f e) z))
    rw [← ir, ← h, ← g2]
    rfl
  · obtain ⟨_, ⟨e, a, rfl⟩, b⟩ := nc y my cy ⟨U.toSubgroup.map f, SurfaceGroupOuterActions.C.isOpenMap_of_surjective_continuous sf cf _ U.isOpen⟩
    refine ⟨e, a, fun q o => b q ?_⟩
    rw [← i1, Subgroup.mem_map_iff_mem ij'] at o
    exact ⟨_, o, hκ _ _⟩
end ProPGrothendieck.MarkedSurfaceGroups
