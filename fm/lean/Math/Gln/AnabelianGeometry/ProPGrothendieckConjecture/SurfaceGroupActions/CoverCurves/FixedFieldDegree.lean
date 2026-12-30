import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelFormDegrees
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField
theorem transcendental_and_relfinrank_eq_deg {k E : Type} [Field k] [Field E] [Algebra k E] (M : CoordinatisedFunctionField k) (e : M.F →ₐ[k] E) : Transcendental k (e M.x) ∧ IntermediateField.relfinrank k⟮e M.x⟯ e.fieldRange = M.deg := by
  let φ := IsScalarTower.toAlgHom k (RatFunc k) M.F
  refine ⟨fun h => RatFunc.transcendental_X ((isAlgebraic_algHom_iff (e.comp φ) (e.comp φ).injective).1 h), ?_⟩
  have a : φ.fieldRange = k⟮M.x⟯ := by rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [← Set.image_singleton, ← IntermediateField.adjoin_map, AlgHom.fieldRange_eq_map, IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right, ← a]
  exact (Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl M.F) (by ext; rfl)).symm
theorem embeddedFunctionFieldPlaces_holds : EmbeddedFunctionFieldPlaces := by
  intro p _ X M e
  obtain ⟨ht, hd⟩ := transcendental_and_relfinrank_eq_deg M e
  let _ : Algebra M.F X.Ω := (e : M.F →+* X.Ω).toAlgebra
  have : IsScalarTower (Qb p) M.F X.Ω := .of_algebraMap_eq fun a => (e.commutes a).symm
  have : CharZero M.F := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have alg : Algebra.IsAlgebraic M.F X.Ω := by
    have h1 := trdeg_add_eq (Qb p) M.F (A := X.Ω)
    rw [X.dim] at h1
    have : Algebra.Transcendental (Qb p) M.F := ⟨⟨M.x, fun h => ht (h.algHom e)⟩⟩
    have h2 : 0 < Algebra.trdeg (Qb p) M.F := trdeg_pos _ _
    rw [← trdeg_eq_zero_iff]
    by_contra h3
    have h4 := add_le_add (Cardinal.one_le_iff_ne_zero.2 h2.ne') (Cardinal.one_le_iff_ne_zero.2 h3)
    rw [h1] at h4
    norm_num at h4
  have gal := isGalois_of_isAlgClosed_charZero M.F X.Ω
  have dn : ∀ g : X.Ω ≃ₐ[M.F] X.Ω, ∃ s ∈ X.PointwiseFixingSubgroup (Set.range e), ∀ z, s z = g z := fun g =>
    ⟨(g.restrictScalars (Qb p)).restrictScalars ℚ_[p], mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 g.commutes), fun _ => rfl⟩
  refine ⟨fun V v => ?_, fun P => ?_, fun z => ⟨fun h s hs => mem_Fx_iff_forall_apply_eq.1 hs z h, fun h => ?_⟩, exists_derivation_apply_eq_one₂ ht (isAlgebraic_adjoin_transcendental ht), fun D h f => ?_, hd, fun V P v o => ?_⟩
  · refine ⟨⟨V.comap (algebraMap M.F X.Ω), fun c => show e _ ∈ V from (e.commutes c).symm ▸ c_mem_valuationSubring v c, fun h => v.1 ?_⟩, fun _ => Iff.rfl, fun P o => Subtype.ext (SetLike.ext o)⟩
    have hm : ∀ a : M.F, algebraMap M.F X.Ω a ∈ V := fun a => by
      have : a ∈ V.comap (algebraMap M.F X.Ω) := by rw [h]; trivial
      exact this
    refine eq_top_iff.2 fun z _ => ?_
    let : Algebra M.F V := ((algebraMap M.F X.Ω).codRestrict V hm).toAlgebra
    have : IsScalarTower M.F V X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := M.F) z).tower_top (A := V))
    exact y.2
  · obtain ⟨V, h, l⟩ := IsLocalRing.exists_factor_valuationRing ((e : M.F →+* X.Ω).comp P.1.subtype)
    have o : Ovp e V P := fun f => ⟨fun m => h ⟨f, m⟩, fun m => (P.1.mem_or_inv_mem f).elim id fun i => by
      by_cases n : f = 0
      · rw [n]; exact zero_mem _
      obtain ⟨y, hy⟩ := (l.map_nonunit ⟨_, i⟩ (.of_mul_eq_one ⟨e f, m⟩ (Subtype.ext (by simp [n])))).exists_right_inv
      have : f⁻¹ * y = 1 := congrArg Subtype.val hy
      rw [(inv_mul_eq_one₀ n).1 this]; exact y.2⟩
    exact ⟨V, Pl_iff_ne_top_and_c_mem.2 ⟨fun t => P.2.2 (eq_top_iff.2 fun f _ => (o f).2 (by rw [t]; trivial)), fun a => (e.commutes a) ▸ (o _).1 (P.2.1 a)⟩, o⟩
  · exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M.F) z).2 fun g => by
      obtain ⟨s, hs, a⟩ := dn g
      rw [← a, h s hs]
  · have := (SurfaceActionLimitTower.C.derivation_eq_differential_div_of_apply_eq_one (F := M.F) D h f).2
    rw [dx_coordinate_eq_one, div_one] at this
    exact this.symm
  · have eqv : (P.1.valuation).IsEquiv (V.valuation.comap (e : M.F →+* X.Ω)) := by
      rw [Valuation.isEquiv_iff_val_le_one]
      intro x
      rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
      exact o x
    obtain ⟨w0, h0⟩ := exists_isUnif_thm P
    refine ⟨fun V' o' => ?_, fun f m => (ev_eq_of_valuation_sub_c_lt_one v ?_).symm, eqv, ⟨w0, h0⟩, fun w => ⟨⟨fun h => ⟨⟨w, rfl⟩, eqv.lt_one_iff_lt_one.1 h.2.1, ?_⟩, fun h => ?_⟩, fun h => ⟨by simpa using h.1, fun f n => ?_⟩⟩⟩
    · obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M.F) V V' (SetLike.ext fun f => (o f).symm.trans (o' f))
      obtain ⟨s, m, a⟩ := dn g
      exact ⟨s, m, smul_valuationSubring_eq_iff₂.2 fun f => a f ▸ h f⟩
    · have := eqv.lt_one_iff_lt_one.1 (valuation_sub_ev_lt_one P m)
      rwa [Valuation.comap_apply, map_sub, RingHom.coe_coe, e.commutes] at this
    · rintro _ ⟨a, rfl⟩ l
      exact (eqv _ _).1 (h.2.2 a (eqv.lt_one_iff_lt_one.2 l))
    · have b : ∀ a, P.1.valuation a < 1 → P.1.valuation a ≤ P.1.valuation w := fun a l => (eqv _ _).2 (h.2.2 _ ⟨a, rfl⟩ (eqv.lt_one_iff_lt_one.1 l))
      refine ⟨?_, eqv.lt_one_iff_lt_one.2 h.2.1, b⟩
      rintro rfl
      exact h0.1 (by simpa using b w0 h0.2.1)
    · rw [← map_zpow₀, ← map_zpow₀]
      exact eqv.eq_iff.1 (by rw [map_zpow₀]; exact ord_spec P h n)
end ProPGrothendieck.NodalCurveReduction
