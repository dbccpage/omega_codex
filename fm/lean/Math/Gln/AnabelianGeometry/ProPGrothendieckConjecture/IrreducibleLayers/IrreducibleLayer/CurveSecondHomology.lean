import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CurveCriterionStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FunctionField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.Part01

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ Cardinal
theorem subPadic_of_finiteOverPurelyTranscendental (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K] (h : IsFiniteOverPurelyTranscendental₂ K) : IsSubPadic p K := by
  obtain ⟨h, T, hx, f⟩ := h
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' ℚ ℚ_[p]
  have c : 𝔠 ≤ #κ := by
    have := hy.isAlgebraic_field
    have a := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ (Set.range y)) ℚ_[p])
    have b := ((le_max_iff.1 a).resolve_right aleph0_lt_continuum.not_ge).trans (IntermediateField.cardinalMk_adjoin_le ℚ _)
    rw [Cardinal.mkRat, le_max_iff, le_max_iff] at b
    exact ((b.resolve_right aleph0_lt_continuum.not_ge).resolve_left aleph0_lt_continuum.not_ge).trans mk_range_le
  obtain ⟨e⟩ := (le_def _ _).1 (((mk_le_of_injective hx.injective).trans h).trans c)
  have s := sk_hom hx (hy.1.comp e e.injective)
  rw [Subtype.range_coe] at s
  exact OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p (adjoin ℚ T) K ⟨ℚ_[p], inferInstance, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, s⟩ (fg_top_iff.2 inferInstance)
theorem curve_Hx_of_Gc_second_homology (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (hp : p ≠ 2) (sK : IsSubPadic p K) : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk - g a b hs hpro gc e c o
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, B, t1, -, t3⟩ := curve_group_fixes_function_field_generators p Y Ω _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ gc
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
  obtain ⟨τ, v⟩ := t3 e
  rw [show c = κ e from funext fun y => ij ((o y).trans (hκ e y).symm)]
  exact (h2_action_iff_forall_om_comp_eq_mul a b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T t1 hζ (σ := (π e).toRingEquiv) (τ := τ) ⟨v.1, v.2.1, by simp⟩)
theorem singleLayerCurveCriterion_of (bb : IR.BB) (bp : SingleIrreducibleLayerTheorem) (pf : FiniteOverTranscendentalClosure) : SingleLayerCurveCriterion := by
  intro p _ K _ _ hp h Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u
  replace h := h.elim id (pf K).1
  have k := fun c => bb p K hp (subPadic_of_finiteOverPurelyTranscendental p h) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u (curve_Hx_of_Gc_second_homology p K hp (subPadic_of_finiteOverPurelyTranscendental p h) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u c)
  exact ⟨fun o => (k (bp p K hp h Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u o)).1 o, fun o => (k o.1).2 o⟩
theorem curveCriterionExample_of_finitelyFixed (m : IR.FinitelyFixedExample) : CurveCriterionExample := fun p _ r d hp hr hd H => m p r d hp hr hd (by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u rfl t ⟨S, o⟩
  exact H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b s u t ⟨S, fun s σ x y => (o s σ x y).imp fun _ z => ⟨z.1, z.2.2⟩⟩)
theorem curveSecondHomology_ae {p r d : ℕ} [Fact p.Prime] {K Ω Q E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Q →* E}
    {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : IsGaloisExtensionBy j π κ) (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n})
    (iff : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Algebra.trdeg K F = d → ¬ G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹})
    {a b : Fin r → Q} (sf : IsProPSurfaceGroup p a b) (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (t : Algebra.trdeg K Ω = d) : ¬ G1 p {k | ∃ e, π e ∈ Ge _ ∧ ∀ y, j (k y) = e * j y * e⁻¹} := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  have H := iff Ω Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm) a b sf pro ((hs_tr _).trans t)
  simpa only [show ∀ e, π' e ∈ Ge _ ↔ π e ∈ Ge _ from fun e => (mem_Ge_iff_fixes_algebraic _ (π' e)).trans (mem_Ge_iff_fixes_algebraic _ (π e)).symm] using H
theorem purelyTranscendentalExample_of (fc : IR.FinitelyFixedComplexBases) (m : IR.FinitelyFixedExample) : PurelyTranscendentalExample := by
  obtain ⟨I, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  obtain ⟨K, pt, _⟩ : ∃ K : Subfield ℂ, IsFiniteOverPurelyTranscendental₂ K ∧ Algebra.IsAlgebraic K ℂ := by
    let x' : I → adjoin ℚ (Set.range x) := fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have t : adjoin ℚ (Set.range x') = ⊤ := lift_injective _ ((lift_adjoin _ _ _).trans ((congrArg _ (Set.range_comp Subtype.val x').symm).trans (lift_top _ _).symm))
    exact ⟨(adjoin ℚ (Set.range x)).toSubfield, ⟨(mk_subtype_le _).trans mk_complex.le, Set.range x', (AlgebraicIndependent.of_comp (x := x') (val _) hx.1).to_subtype_range,
      .of_surjective (Algebra.linearMap (adjoin ℚ (Set.range x')) _) fun y => ⟨⟨y, t.ge mem_top⟩, rfl⟩⟩, hx.isAlgebraic_field⟩
  refine ⟨K, pt, fun p _ g d hp hr hd H => m p g d hp hr hd ?_⟩
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu _ a b hs hpro rfl ht r s
  classical
  have sK := subPadic_of_finiteOverPurelyTranscendental p pt
  have gc := ((fc p ℂ hp mk_complex.le Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu _ a b hs hpro).1 ⟨r, s⟩).1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := _, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  have ak : ∀ c, IsAlgebraic K (algebraMap ℂ Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin ℂ (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (A : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ o⟩) x.2
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, B, t1, t2, t3⟩ := curve_group_fixes_function_field_generators p Y Ω _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ gc
  obtain ⟨C, hC⟩ := OpenSubgroupCriterionThirdCase.oneFibre_MD_holds p Y Ω T t1 ι B fun z o => t2 ▸ subset_adjoin _ _ o
  obtain ⟨D, _, _, _, _, _, i, ρ, μ, Φ, ic, ii, ρc, ρk, hμ, ov, -, sj⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov T (adjoin K (A : Set Ω)) B t2
  have ex : TowerLevels₃.IsGaloisExtensionBy i ρ μ := ⟨ic, ii, ρc, Subgroup.isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨C, fun s o => by
    obtain ⟨τ, c, v⟩ := hC s.toRingEquiv o
    obtain ⟨u, w, -⟩ := sj s τ c v
    exact ⟨u, w⟩⟩), ρk, hμ⟩
  have dn : ∀ e, ∃ u, ρ u ∈ Ge _ ∧ ⇑(ρ u) = π e ∧ μ u = κ e := fun e => by
    obtain ⟨s, o, -⟩ := exists_algEquiv_adjoin_of_fixes₃ (K := K) (A := A) (π e).toRingEquiv (fun c => (π e).commutes (algebraMap ℂ _ c.1)) fun z o => (π e).commutes ⟨z, subset_adjoin _ _ o⟩
    obtain ⟨τ, v⟩ := t3 e
    obtain ⟨u, rfl, w⟩ := sj s τ _ (o ▸ v)
    refine ⟨u, (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => ?_, o, w⟩
    obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (m.tower_top ℂ)
    exact (congrFun o _).trans ((π e).commutes (algebraMap ℂ _ c))
  have u0 : ∀ s ∈ Ge (adjoin K (A : Set Ω)), ∃ t : Ω ≃ₐ[adjoin ℂ (A : Set Ω)] Ω, ⇑t = s := fun s m =>
    (exists_algEquiv_adjoin_of_fixes₃ s.toRingEquiv (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 m _ (ak c)) fun z o => s.commutes ⟨z, subset_adjoin _ _ o⟩).imp fun _ h => h.1
  have up : ∀ u, ρ u ∈ Ge _ → ∃ e, ⇑(π e) = ρ u ∧ κ e = μ u := fun u m => by
    obtain ⟨t, o⟩ := u0 _ m
    obtain ⟨e, rfl⟩ := ho t
    obtain ⟨v, -, x, y⟩ := dn e
    obtain ⟨q, w⟩ := ρk.le (show u * v⁻¹ ∈ ρ.ker by simp [show ρ u = ρ v from DFunLike.coe_injective (x.trans o).symm])
    refine ⟨j q * e, by rw [map_mul, show π (j q) = 1 from hk.ge ⟨q, rfl⟩, one_mul, o], ?_⟩
    rw [map_mul, kj, ← y, ← inv_mul_cancel_right u v, ← w, map_mul]
    exact congrArg (· * _) (MulEquiv.ext fun x => ii (by rw [hμ]; simp))
  refine curveSecondHomology_ae A ex ?_ H hs hpro (by rw [← ht, hs_tr, ← trdeg_add_eq K ℂ, trdeg_eq_zero (R := K), zero_add]) (by
    rwa [show {c : Q → Q | ∃ u, ρ u ∈ Ge _ ∧ ∀ y, i (c y) = u * i y * u⁻¹} = {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} from Set.ext fun c =>
      ⟨fun ⟨u, a, b⟩ => (up u a).imp fun e o y => by rw [← hκ, o.2, ii ((b y).trans (hμ u y).symm)], fun ⟨e, b⟩ => (dn e).imp fun u o => ⟨o.1, fun y => by rw [← hμ, o.2.2, ij ((b y).trans (hκ e y).symm)]⟩⟩])
  · rintro s ⟨n, hn, h⟩ -
    obtain ⟨t, o⟩ := u0 s (f4_ge s n hn.ne_top h)
    obtain ⟨n', h1, h3⟩ := exists_isMaximal_inertia_of_ne_top (U := integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) (V := integralClosure (Algebra.adjoin ℂ (A : Set Ω)) Ω) (mem_integralClosure_adjoin_iff_of_isAlgebraic K _) s n hn.ne_top h
    obtain ⟨e, rfl, h4⟩ := hu n' h1 t (o ▸ h3)
    obtain ⟨u, -, x, y⟩ := dn e
    exact ⟨u, DFunLike.coe_injective (x.trans o), y.trans (MulEquiv.ext fun q => ij (by rw [hκ, h4, mul_inv_cancel_right]; rfl))⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
