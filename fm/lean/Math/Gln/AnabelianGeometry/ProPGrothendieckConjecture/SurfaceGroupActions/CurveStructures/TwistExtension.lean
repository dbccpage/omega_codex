import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open Filter MvPolynomial IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem exists_isSmoothFibreTower (S : NodalCurveWithGroup p Y.Q Y.g) (k0 : S.k = 0) : ∃ (T : BranchedGaloisCover (Qb p) Y.Q) (i : T.KK →ₐ[Qb p] S.X.Ω) (t : _) (D : _) (D' : _), isSmoothFibreTower i t D D' := by
  obtain ⟨r0, T, i, h1, h2, h3, h4, h5⟩ := weightCriterion_tw_holds p Y S k0
  obtain ⟨t, mt, it⟩ : S.t ∈ (fx (Qb p) T.af ⊤).map i := h2 ▸ (S.curveCondition 0).1
  obtain ⟨D, d⟩ := exists_derivation_apply_eq_one₂ S.tr (isAlgebraic_adjoin_transcendental S.tr)
  obtain ⟨D', d'⟩ := exists_derivation_apply_eq_one T i mt D (by rw [← it] at d; exact d)
  exact ⟨T, i, t, D, D', k0, r0, h1, h2, h3, h4, h5, mt, it, d, d'⟩
theorem curveRestriction_eqv [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {S S' : NodalCurveWithGroup p Y.Q Y.g} {G : Type} [Group G] [Fintype G] {h : ℕ} {r : Y.Q →* G} {x : Ix h → Y.Q} (hL : IsDeepLayerWithGenerators p Y.g r x) (h2 : 2 ≤ h) (d : Dim p (S.CocycleValueSpan r.ker x))
    (e : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan r.ker x ζ = S'.CocycleValueSpan r.ker x ζ) {ω ρ F ω' ρ' F'} (c : IsLayerChowData (h := h) S r ω ρ F) (c' : IsLayerChowData (h := h) S' r ω' ρ' F') : Eqv ρ F ρ' F' := by
  refine orb_holds₂ (Qb p) G h (4 * h - 4) h2 ρ ρ' F F' ((chx_holds p Y.Q G Y.g h r x Y.pro hL S).2 _ _ _ c) ((chx_holds p Y.Q G Y.g h r x Y.pro hL S').2 _ _ _ c') fun n => ?_
  obtain ⟨ρ₀, -, hA⟩ := periodMatrixExists_holds p Y.Q G Y.g h r x Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨A₁, F₁, hA₁, hP₁, -, hs₁, -, he₁⟩ := hA S ω ρ _ c
  obtain ⟨A₂, F₂, hA₂, hP₂, -, hs₂, -, he₂⟩ := hA S' ω' ρ' _ c'
  obtain ⟨u, hu, hF⟩ := periodRigidity_holds p Y.Q G Y.g h r x Y.pro hL S S' F₁ F₂ d e ⟨_, _, _, _, c, hA₁, hP₁⟩ ⟨_, _, _, _, c', hA₂, hP₂⟩
  obtain ⟨c₁, hc₁, hv₁⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₁
  obtain ⟨c₂, hc₂, hv₂⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₂
  have J := (tower_gridRelationsBaseChange ℂ_[p] G h (4 * h - 4) h2 (Ix h) ρ₀ F₂ n).2 (Fin h)
  have E := (J (fun q => (ρ q).map (algebraMap _ ℂ_[p])) _ A₁ (u * c₁) (mul_ne_zero hu hc₁) hs₁ he₁ fun a b => by rw [hF, smul_eval, hv₁, mul_assoc]).symm.trans
    (J (fun q => (ρ' q).map (algebraMap _ ℂ_[p])) _ A₂ c₂ hc₂ hs₂ he₂ hv₂)
  rw [(tower_gridRelationsBaseChange (Qb p) G h (4 * h - 4) h2 (Fin h) ρ _ n).1 ℂ_[p] (algebraMap _ _), (tower_gridRelationsBaseChange (Qb p) G h (4 * h - 4) h2 (Fin h) ρ' _ n).1 ℂ_[p] (algebraMap _ _)] at E
  exact le_antisymm (eq_desc_le _ _ E.le) (eq_desc_le _ _ E.ge)
theorem exists_algEquiv_extending_of_isAlgebraic {k A A' Ω Ω' : Type} [Field k] [Field A] [Field A'] [Field Ω] [Field Ω'] [Algebra k A] [Algebra k A'] [Algebra k Ω] [Algebra k Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    (i : A →ₐ[k] Ω) (i' : A' →ₐ[k] Ω') (θ : A' ≃ₐ[k] A) (h : Algebra.IsAlgebraic i.fieldRange Ω) (h' : Algebra.IsAlgebraic i'.fieldRange Ω') : ∃ Θ : Ω' ≃ₐ[k] Ω, ∀ z, Θ (i' z) = i (θ z) := by
  have : IsAlgClosure i.fieldRange Ω := ⟨inferInstance, h⟩
  have : IsAlgClosure i'.fieldRange Ω' := ⟨inferInstance, h'⟩
  let e : i'.fieldRange ≃ₐ[k] i.fieldRange := (AlgEquiv.ofInjectiveField i').symm.trans (θ.trans (AlgEquiv.ofInjectiveField i))
  have hΘ : ∀ z, IsAlgClosure.equivOfEquiv Ω' Ω e.toRingEquiv (i' z) = i (θ z) := fun z => (IsAlgClosure.equivOfEquiv_algebraMap Ω' Ω e.toRingEquiv ⟨_, z, rfl⟩).trans
    (congrArg (fun w => i (θ w)) ((AlgEquiv.ofInjectiveField i').symm_apply_apply z))
  exact ⟨{ IsAlgClosure.equivOfEquiv Ω' Ω e.toRingEquiv with commutes' := fun c => by rw [← i'.commutes, ← i.commutes, ← θ.commutes]; exact hΘ _ }, hΘ⟩
theorem curveRestriction_T2 (i1 : I1) (i2 : I2) : T2 := by
  intro p _ _ Y S S' k k' H
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨T, i, t, D, D', A⟩ := exists_isSmoothFibreTower S k
  obtain ⟨T', i', t', E, E', A'⟩ := exists_isSmoothFibreTower S' k'
  obtain ⟨G, _, _, r, h, x, ⟨cf, fs⟩, -⟩ := j_lev weightCriterion_sy_holds p Y sg
  obtain ⟨N, hN⟩ := tower_allTowerPrimeProperty p _ Y.Q _ _ sg T A.auxiliaryFullCondition
  obtain ⟨N', hN'⟩ := tower_allTowerPrimeProperty p _ Y.Q _ _ sg T' A'.auxiliaryFullCondition
  obtain ⟨θ, hθ⟩ := i2 p Y T' T A'.auxiliaryFullCondition A.auxiliaryFullCondition G r cf (by
    filter_upwards [cf.2 N, cf.2 N'] with l a a'
    have L := (fs l).1
    have h2 : 2 ≤ h l := by obtain ⟨x', -, hx⟩ := L.2.2.1; exact hx.1
    obtain ⟨ω, ρ, F, c⟩ := (chx_holds p Y.Q _ Y.g _ _ _ Y.pro L S).1
    obtain ⟨ω', ρ', F', c'⟩ := (chx_holds p Y.Q _ Y.g _ _ _ Y.pro L S').1
    obtain ⟨w, w1, w2⟩ := smoothFibreTower_level_of_cz A (r l) c
    obtain ⟨w', w1', w2'⟩ := smoothFibreTower_level_of_cz A' (r l) c'
    obtain ⟨d, e⟩ := H _ _ (x l) ⟨L.2.1, L.2.2.1⟩
    obtain ⟨v, v1, v2⟩ := (allTowerFirstProperty_holds _ _ T _ (r l) _ w _ _ h2 w2).2.2 _ _ (curveRestriction_eqv L h2 d e c c')
    exact i1 p Y T' T A'.auxiliaryFullCondition A.auxiliaryFullCondition _ (r l) _ w' v _ _ h2 w2' v1 (hN' _ _ _ _ _ L.2.1 a' w1') (v2.trans (hN _ _ _ _ _ L.2.1 a w1)))
  obtain ⟨Θ, hΘ⟩ := exists_algEquiv_extending_of_isAlgebraic i i' θ (isAlgebraic_of_mem_of_transcendental ⟨t, A.it⟩ S.tr) (isAlgebraic_of_mem_of_transcendental ⟨t', A'.it⟩ S'.tr)
  have mo : ∀ d z, θ (T'.af d z) = T.af d (θ z) := hθ
  refine ⟨Θ, fun y => ?_, fun s hs s' hs' q => T.inj (RingEquiv.ext fun z => i.injective ?_)⟩
  · rw [← A.img, ← A'.img]
    constructor
    · rintro ⟨z, m, q⟩
      obtain ⟨z, rfl⟩ := θ.surjective z
      exact ⟨z, (tower_mem_fixedField_top_iff T' z).2 fun d => θ.injective ((mo d z).trans ((tower_mem_fixedField_top_iff T _).1 m d)), Θ.injective ((hΘ z).trans q)⟩
    · rintro ⟨z, m, rfl⟩
      exact ⟨θ z, (tower_mem_fixedField_top_iff T _).2 fun d => (mo d z).symm.trans (congrArg θ ((tower_mem_fixedField_top_iff T' z).1 m d)), (hΘ z).symm⟩
  · obtain ⟨z, rfl⟩ := θ.surjective z
    show i _ = i _
    rw [A.eqv s hs, ← mo, ← hΘ, ← hΘ, A'.eqv s' hs']
    exact q _
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
