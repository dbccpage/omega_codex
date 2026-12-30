import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FreenessMarkingDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Filter
open scoped Pointwise Matrix
theorem mem_places_over_of_sub_mem_nonunits {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) {V : X.ValuationRings} {a : Qb p} (c : ∀ c, X.c c ∈ V) (h : t - X.c a ∈ V.nonunits) :
    V ∈ X.PP t {a} := by
  rw [ValuationSubring.mem_nonunits_iff] at h
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨fun e => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 h).elim (fun z => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, (sub_eq_zero.1 z).symm⟩)) fun z => z (e ▸ trivial), c⟩
  exact ⟨v, mem_of_valuation_sub_c_lt_one v h, ev_eq_of_valuation_sub_c_lt_one v h⟩
theorem loopsWithProductOne_holds : ProPGrothendieck.SurfaceActionWeightCriterion.LoopsWithProductOne := by
  intro p _ X _ t n a ht ha
  let ψ := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc (Qb p)) X.Ω := ((algebraMap (Qb p)⟮t⟯ X.Ω).comp ψ.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) X.Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap (Qb p)⟮t⟯ X.Ω (ψ _)
    rw [ψ.commutes, ← IsScalarTower.algebraMap_apply]
  have hX : algebraMap (RatFunc (Qb p)) X.Ω RatFunc.X = t := by
    change ((ψ RatFunc.X : (Qb p)⟮t⟯) : X.Ω) = t
    simp [ψ]
  have := isAlgebraic_adjoin_transcendental ht
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) X.Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := (Qb p)⟮t⟯) z).of_ringHom_of_comp_eq ψ.toRingEquiv.toRingHom (RingHom.id _)
    ψ.surjective Function.injective_id rfl⟩
  have : IsAlgClosure (RatFunc (Qb p)) X.Ω := ⟨inferInstance, this⟩
  obtain ⟨F, _, _, _, _, _, _, π, hπ⟩ := PuncturedLineGroup.line_groupProperty_holds (Qb p) X.Ω n a
  obtain ⟨ζ, ν, ⟨z1, -⟩, ⟨c1, O, o1, o2, o3, o4⟩, r, -⟩ := PuncturedLineGroup.markingTheorem_holds (Qb p) X.Ω n a F π (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p).le ha hπ
  choose V v1 v2 _ using c1
  let φ : LocalLinesDensityOne.Geo (Qb p) X.Ω →* X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := MonoidHom.mk' (fun γ => ⟨{ γ.1.toRingEquiv with commutes' := fun c => γ.2 _ ((isAlgebraic_algebraMap c).tower_top _) },
    mem_Fx_insert_Cs_iff.2 ⟨hX ▸ γ.1.commutes _, fun c => γ.2 _ (isAlgebraic_algebraMap c)⟩⟩) fun _ _ => rfl
  have k : ∀ (W : X.ValuationRings) (γ : LocalLinesDensityOne.Geo (Qb p) X.Ω), LocalLinesDensityOne.Ine (Qb p) W γ.1 → (φ γ).1 • W = W := fun W γ h => smul_valuationSubring_eq_iff₂.2 fun z => (h.2 z).symm
  refine ⟨Fin.snoc V O, fun i => φ (ν i), fun i => ?_, fun i => ?_, ?_, ?_, fun y hy => ?_, fun N _ ⟨S, f, l⟩ u => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact k _ _ o3
    | cast i => rw [Fin.snoc_castSucc]; exact k _ _ (v2 i)
  · rw [Fin.snoc_castSucc]; exact mem_places_over_of_sub_mem_nonunits ht (v1 i).2.1 (hX ▸ (v1 i).2.2)
  · rw [Fin.snoc_last]; exact Pl_iff_ne_top_and_c_mem.2 ⟨fun e => o2 (e ▸ trivial), o1⟩
  · rw [Fin.snoc_last]; exact hX ▸ o2
  · have := o4 2 y⁻¹ (by rw [hX, ← hy, inv_pow]; rfl)
    rw [(z1 2).eq_neg_one_of_two_right, map_inv₀, neg_one_mul, ← inv_neg, inv_inj] at this
    exact this
  · have e : π (List.ofFn ν).prod = 1 := by simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using r
    obtain ⟨_, e⟩ := (hπ.2.2 _).1 e
    have := e (N.comap φ) ⟨inferInstance, Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((biInter_mem f).2 fun z _ =>
      ((stabilizer_isOpen_of_isIntegral (K := RatFunc (Qb p)) z).preimage continuous_subtype_val).mem_nhds (one_smul (X.Ω ≃ₐ[RatFunc (Qb p)] X.Ω) z)) fun δ m => l (mem_Fx_iff_forall_apply_eq.2 (Set.mem_iInter₂.1 m))), ?_⟩
    · rw [Subgroup.mem_comap, map_list_prod, List.map_ofFn] at this
      exact this
    · rintro δ ⟨W, b, w1, w2, w3⟩
      obtain ⟨b, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 w1.1
      exact u W (PP_mono (Set.singleton_subset_iff.2 fun ⟨i, e⟩ => w2 i (e ▸ rfl)) (mem_places_over_of_sub_mem_nonunits ht w1.2.1 (hX ▸ w1.2.2))) _ (k _ _ w3)
theorem loopsWithProductOne_of_curveGroupComparison : ProPGrothendieck.SenTheoryCharts.PlaceValuesAndConjugacy → ProPGrothendieck.SurfaceActionWeightCriterion.CurveGroupComparison → ProPGrothendieck.SurfaceActionWeightCriterion.LoopsWithProductOne := fun _ _ => loopsWithProductOne_holds
end ProPGrothendieck.SurfaceActionWeightCriterion
