import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FunctionField

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts
theorem algClosedCase_of_subPadicSubfieldExists (sk : ProPGrothendieck.IR.SubPadicSubfieldExists) : ProPGrothendieck.IR.AlgClosedBaseCase := by
  rintro p _ k _ _ _ hp hc Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk - g a b hs hpro gc
  classical
  obtain ⟨K, _, sK⟩ := sk p k hc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin k (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (A : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ o⟩) x.2
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, B, t1, t2, t3⟩ := curve_group_fixes_function_field_generators p Y Ω _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ gc
  obtain ⟨C, hC⟩ := OpenSubgroupCriterionThirdCase.oneFibre_MD_holds p Y Ω T t1 ι B fun z o => t2 ▸ subset_adjoin _ _ o
  obtain ⟨D, _, _, _, _, _, i, ρ, μ, Φ, -, ii, -, ρk, hμ, -, -, sj⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov T (adjoin k (A : Set Ω)) B t2
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
  have up : ∀ (t : Ω ≃ₐ[adjoin k (A : Set Ω)] Ω) τ c, T.LiesOverWithActionFixing t τ c B → ∃ e, π e = t ∧ κ e = c := fun t τ c o => by
    obtain ⟨e, rfl⟩ := ho t
    obtain ⟨τ', o'⟩ := t3 e
    obtain ⟨u, x, rfl⟩ := sj _ τ c o
    obtain ⟨v, x', y⟩ := sj _ τ' _ o'
    obtain ⟨q, w⟩ := ρk.le (show u * v⁻¹ ∈ ρ.ker by simp [x, x'])
    refine ⟨j q * e, by rw [map_mul, show π (j q) = 1 from hk.ge ⟨q, rfl⟩, one_mul], ?_⟩
    rw [map_mul, kj, ← y, ← inv_mul_cancel_right u v, ← w, map_mul]
    exact congrArg (· * _) (MulEquiv.ext fun x => ii (by rw [hμ]; simp))
  refine ⟨A ∪ C, fun s σ o m => ?_⟩
  obtain ⟨τ, c, v1, v2, v3⟩ := hC s fun z h => o z (Finset.mem_union_right _ h)
  refine ⟨c, continuous_of_isLocallyConstant_action T.inj T.lin.2 c fun z => ?_, (h2_action_iff_forall_om_comp_eq_mul a b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T t1 hζ (σ := s) (τ := τ) ⟨v1, v2, by simp⟩), fun e => ?_⟩
  · obtain ⟨z, rfl⟩ := τ.surjective z
    simp only [← v2]
    exact (isLocallyConstant_orbit_map₂ T.lin.2 z).comp τ
  obtain ⟨θ, w1, w2, w3⟩ := t3 e
  obtain ⟨t, ht, -⟩ := exists_algEquiv_adjoin_of_fixes₃ (K := k) (A := A) ((s.symm.trans (π e).toRingEquiv).trans s) (fun z => by
    obtain ⟨z, rfl⟩ := σ.surjective z
    rw [← m]
    show s (π e (s.symm (s _))) = _
    rw [s.symm_apply_apply]
    exact congrArg s ((π e).commutes (algebraMap k _ z))) fun z h => by
      have r := o z (Finset.mem_union_left _ h)
      show s (π e (s.symm z)) = z
      rw [s.symm_apply_eq.2 r.symm]
      exact (congrArg s ((π e).commutes ⟨z, subset_adjoin _ _ h⟩)).trans r
  have hz : ∀ z, t (s z) = s (π e z) := fun z => by
    rw [ht]
    exact congrArg (fun x => s (π e x)) (s.symm_apply_apply z)
  have tt : ∀ z, (τ * θ * τ⁻¹) (τ z) = τ (θ z) := fun z => congrArg (fun x => τ (θ x)) (τ.symm_apply_apply z)
  obtain ⟨e', x, y⟩ := up t (τ * θ * τ⁻¹) (c * κ e * c⁻¹) ⟨fun z => by
    obtain ⟨z, rfl⟩ := s.surjective z
    rw [← v1, tt, w1, v1, hz], fun d z => by
    obtain ⟨z, rfl⟩ := τ.surjective z
    obtain ⟨d, rfl⟩ := c.surjective d
    rw [← v2, tt, tt, w2, v2]
    simp, fun z h => by
    conv_lhs => rw [← v3 z h, tt, w3 z h, v3 z h]⟩
  refine ⟨e', x ▸ hz, fun c d h => ?_⟩
  rw [← hκ, ij.eq_iff] at h ⊢
  simp [h, y]
end ProPGrothendieck.IR
