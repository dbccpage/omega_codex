import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open scoped Pointwise Matrix
theorem isLocallyConstant_algEquiv_apply {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (z : L) : IsLocallyConstant fun s : L ≃ₐ[K] L => s z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun a => e⁻¹ * a) ⁻¹' (MulAction.stabilizer (L ≃ₐ[K] L) z), (stabilizer_isOpen_of_isIntegral z).preimage (by fun_prop), by simp, fun a ha => ?_⟩
  have : e ((e⁻¹ * a) z) = e z := congrArg _ ha
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
theorem map_mem_iff_of_valuation_sub_lt_one {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (U : ValuationSubring Ω) (s : Ω ≃ₐ[F] Ω) (h : ∀ y ∈ U, U.valuation (s y - y) < 1) (y : Ω) : s y ∈ U ↔ y ∈ U := by
  refine ⟨fun hy => by_contra fun hn => ?_, fun hy => by simpa using add_mem ((U.valuation_le_one_iff _).1 (h y hy).le) hy⟩
  have y0 : y ≠ 0 := fun e => hn (e ▸ zero_mem U)
  have h1 : 1 < U.valuation y := not_le.1 fun l => hn ((U.valuation_le_one_iff _).1 l)
  have h2 : U.valuation y⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := U.valuation.map_add_lt (h _ ((U.valuation_le_one_iff _).1 h2.le)) h2
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa))] at h3
  exact h3.not_ge ((U.valuation_le_one_iff _).2 hy)
variable {p : ℕ} [Fact p.Prime]
theorem exists_restriction_hom_constants (X : ClosedCurveField p) (F : IntermediateField ℚ_[p] X.Ω) : ∃ r : (X.Ω ≃ₐ[F] X.Ω) →* padicAbsGaloisGroup p, ∀ s a, X.c (r s a) = s (X.c a) :=
  ⟨X.res.comp (MonoidHom.mk' (fun s => s.restrictScalars ℚ_[p]) fun _ _ => rfl), fun s a => c_res_eq_apply_c (s.restrictScalars ℚ_[p]) a⟩
theorem exists_ringEquiv_algebraicClosure_constants (X : ClosedCurveField p) : ∃ ι : Qb p ≃+* algebraicClosure ℚ_[p] X.Ω, ∀ a, (ι a : X.Ω) = X.c a :=
  ⟨RingEquiv.ofBijective (X.c.codRestrict (algebraicClosure ℚ_[p] X.Ω) fun a => mem_algebraicClosure_iff.2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, rfl⟩))
    ⟨RingHom.injective _, fun y => (isAlgebraic_padic_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 y.2)).imp fun _ h => Subtype.ext h⟩, fun _ => rfl⟩
theorem exists_pullback_res_sign (X : ClosedCurveField p) (F : IntermediateField ℚ_[p] X.Ω) [Algebra.IsAlgebraic F X.Ω] (δ : (X.Ω ≃ₐ[F] X.Ω) →* ℤˣ) (hδ : Continuous δ) {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (ε : Z.E →* ℤˣ) (T : IsQuadraticTwist Z ε) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Y.Q →* E) (π : E →* (X.Ω ≃ₐ[F] X.Ω)) (f : E →* Z.E),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ (∀ e, ε (f e) = δ (π e) ∧ (∀ a, X.c (Z.pr (f e) a) = π e (X.c a)) ∧
        ∀ q, j (Z.κ (f e) q) = e * j q * e⁻¹) ∧ ∀ s, δ s = 1 → (∀ a, s (X.c a) = X.c a) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e := by
  obtain ⟨r, hr⟩ := exists_restriction_hom_constants X F
  have := isGalois_of_isAlgClosed_of_charZero F
  have : T2Space (X.Ω ≃ₐ[F] X.Ω) := krullTopology_t2
  let E : Subgroup (Z.E × (X.Ω ≃ₐ[F] X.Ω)) := ((Z.pr.prod ε).comp (MonoidHom.fst _ _)).eqLocus ((r.prod δ).comp (MonoidHom.snd _ _))
  have mE : ∀ x, x ∈ E ↔ (Z.pr.prod ε) x.1 = (r x.2, δ x.2) := fun _ => Iff.rfl
  have mE' : ∀ x, x ∈ E ↔ (∀ a, X.c (Z.pr x.1 a) = x.2 (X.c a)) ∧ ε x.1 = δ x.2 := fun x => by
    simp only [mE, MonoidHom.prod_apply, Prod.mk.injEq, ← hr, X.c.injective.eq_iff, AlgEquiv.ext_iff]
  have cl : IsClosed (E : Set (Z.E × (X.Ω ≃ₐ[F] X.Ω))) := by
    have : (E : Set (Z.E × (X.Ω ≃ₐ[F] X.Ω))) = (⋂ a, (fun x => (Z.pr x.1 a, x.2 (X.c a))) ⁻¹' {y | X.c y.1 = y.2}) ∩ {x | ε x.1 = δ x.2} := by
      ext x; simp [mE']
    rw [this]
    refine (isClosed_iInter fun a => ⟨?_⟩).inter (isClosed_eq (T.1.comp continuous_fst) (hδ.comp continuous_snd))
    exact (((isLocallyConstant_algEquiv_apply a).comp_continuous (Z.con.2.2.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply (X.c a)).comp_continuous continuous_snd)) _ᶜ
  have hj : ∀ q, Z.j.prod 1 q ∈ E := fun q => by
    have : Z.j q ∈ (Z.pr.prod ε).ker := T.2.2.1 ▸ ⟨q, rfl⟩
    rw [mE]; simpa using this
  refine ⟨E, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 cl.isCompact, inferInstance, (Z.j.prod 1).codRestrict E hj, (MonoidHom.snd _ _).comp E.subtype,
    (MonoidHom.fst _ _).comp E.subtype, (Z.con.1.prodMk continuous_const).subtype_mk _, fun a b h => Z.con.2.1 (congrArg (·.1.1) h), continuous_snd.comp continuous_subtype_val,
    fun s => ?_, ?_, fun e => ⟨((mE' _).1 e.2).2, ((mE' _).1 e.2).1, fun q => ?_⟩, fun s h1 h2 => ⟨⟨(1, s), ?_⟩, rfl, fun q => ?_⟩⟩
  · obtain ⟨e, he⟩ := T.2.1 (r s, δ s)
    exact ⟨⟨(e, s), he⟩, rfl⟩
  · ext ⟨⟨e, s⟩, h⟩
    refine ⟨fun h1 => ?_, fun ⟨q, hq⟩ => hq ▸ rfl⟩
    obtain rfl : s = 1 := h1
    have : e ∈ (Z.pr.prod ε).ker := by rw [mE] at h; simpa using h
    obtain ⟨q, rfl⟩ := T.2.2.1 ▸ this
    exact ⟨q, rfl⟩
  · exact Subtype.ext (Prod.ext (Z.inn _ _).1 (by simp))
  · rw [mE']; simp [h1, h2]
  · exact Subtype.ext (Prod.ext (by simp) (by simp))
theorem mu_of_cb_tq_th_ln_f1 (cb : CurveChangeOfConstants) (tq : QuadraticTwistExists) (th : TwistCyclotomicOnHomology) (ln : LineWithDoubleCover) (f1 : F1) : SettingCounterexampleExists := by
  intro p r hp h2 hr H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨D, δ, cv, hδ, ⟨s0, hs0, hs1⟩, hu, hd⟩ := ln p X h2 _ c.tr
  obtain ⟨Y, Z, ε, hg, T⟩ := tq p r h2 hr
  have := cv.2.2.2.1
  obtain ⟨E, _, _, _, _, _, j, π, f, j1, j2, p1, p2, p3, hf, hi⟩ := exists_pullback_res_sign X _ δ hδ Z ε T
  obtain ⟨ι, hι⟩ := exists_ringEquiv_algebraicClosure_constants X
  have ur : ∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e := fun U hU s hs => by
    obtain ⟨r, hr⟩ := exists_restriction_hom_constants X ℚ_[p]⟮c.τ 0 ^ 2⟯
    have : ∀ a, s (X.c a) = X.c a := fun a => by
      have := hs _ (c_mem_valuationSubring hU.1 a)
      rwa [← hr, ← map_sub, valuation_c_lt_one_iff hU.1, sub_eq_zero, ← X.c.injective.eq_iff, hr] at this
    exact hi s (hu U hU s (map_mem_iff_of_valuation_sub_lt_one U s hs) (this _)) this
  have kc : ∀ e (k : Y.Q → Y.Q), (∀ q, j (k q) = e * j q * e⁻¹) → k = Z.κ (f e) := fun e k h => funext fun q => j2 (by rw [h, (hf e).2.2])
  have fb : ∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → SurfaceActionLimitTower.FibreIsCompleteCurve p j π V := fun V hV => by
    refine ⟨ℚ_[p]⟮ι (X.ev V (c.τ 0))⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), cb p _ _ _ _ _ (algebraMap _ _) ι _ _ (fun a => Subtype.ext ?_) ?_ T.2.2.2.1⟩
    · rw [hι]; exact (IsScalarTower.algebraMap_apply _ _ _ a).symm
    · rintro σ σ' k h ⟨e, e1, e2, e3⟩
      refine ⟨f e, (hf e).1.trans (hu V hV _ e1 ?_), AlgEquiv.ext fun a => X.c.injective ?_, kc e k e3⟩
      · rw [← hι, ← e2]
        exact congrArg _ (σ'.commutes ⟨_, mem_adjoin_simple_self _ _⟩)
      · rw [(hf e).2.1, ← hι, ← hι, h, e2]
  have dn : SurfaceActionLimitTower.CurveFibrePointsDense p D j π := fun g g1 g2 η hη => (hd g g1 g2 η hη).imp fun V h => ⟨h.1, fb V h.1, h.2⟩
  have on : ∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ SurfaceActionLimitTower.FibreIsCompleteCurve p j π V :=
    (dn _ (mem_adjoin_simple_self _ _) (fun h => c.tr (isAlgebraic_Qb_iff_mem_Cs.2 (isAlgebraic_padic_iff_mem_Cs.1 (h.of_pow two_pos)))) 1 one_pos).imp fun V h => ⟨h.1, h.2.1⟩
  have hc : SurfaceActionLimitTower.ActsOnSecondHomologyByCharacter p j π Y.a Y.b := fun e k hk l m hl hm => by
    rw [kc e k hk, CurvesBelowTowersStatements.chi_eq p X.c (Z.pr (f e)).toRingEquiv (π e).toRingEquiv (hf e).2.1]
    exact th p Y Z ε T (f e) (fun x => (l x).toAdd) (fun x => (m x).toAdd) ⟨hl.continuousOn, fun x _ y _ => by simp⟩ ⟨hm.continuousOn, fun x _ y _ => by simp⟩
  have wn := f1 p ℚ_[p] X.Ω Y.Q E _ D Y.g Y.a Y.b j π h2 cv Y.sf Y.pro j1 j2 p1 p2 p3 ur on
  obtain ⟨e, rfl⟩ := p2 s0
  obtain ⟨u, hq⟩ := H p ℚ_[p] X.Ω Y.Q E _ D Y.g Y.a Y.b j π h2 cv Y.sf Y.pro j1 j2 p1 p2 p3 ur rfl hg dn on wn.1 wn.2 hc fb e hs0
  refine hs1 ((hf e).1.symm.trans (T.2.2.2.2 _ u (AlgEquiv.ext fun a => X.c.injective ?_) (MulEquiv.ext fun y => j2 ?_)))
  · rw [(hf e).2.1]; exact (mem_Ge_iff_fixes_algebraic _ _).1 hs0 _ (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, rfl⟩)
  · rw [(hf e).2.2, hq]; rfl
theorem mu_and_mw_of_quadraticTwistExists : PlaceValuesAndConjugacy → CurveChangeOfConstants → QuadraticTwistExists → TwistCyclotomicOnHomology → LineWithDoubleCover → F1 → SettingCounterexampleExists ∧ SurfaceActionLimitTower.NonInnerSurfaceExtensionExamples := fun _ cb tq th ln f1 =>
  ⟨mu_of_cb_tq_th_ln_f1 cb tq th ln f1, fun q r h1 h2 h3 H => mu_of_cb_tq_th_ln_f1 cb tq th ln f1 q r h1 h2 h3 fun p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 _ =>
    H p K Ω Q E F D g a b j π a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
