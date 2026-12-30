import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveFibreBaseExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups IsPadicPower₄)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open scoped Pointwise Matrix
theorem ko_of_f0_la_bi_fn : TowerLevels₃.F0 → TowerLevels₃.LA → TowerLevels₃.LevelsBind → TowerLevels₃.TowerFixedField₂ → NodalOpenImage := by
  intro f0 la bi fn p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P 𝓘 K κ₀ _ _ _ _ _ I A hP sK law ce kp fi
  have L := la p k Q hp hk F E j π κ sp ex P 𝓘 K κ₀ I A hP sK law ce kp fi
  obtain ⟨k₀, -, h⟩ := fi
  have : IsAlgClosed κ₀ := IsAlgClosure.isAlgClosed K
  obtain ⟨-, k₁, _, _, _, T₀, i, ty, rfl⟩ := TowerLevels₃.exists_tower_placeStabilizers_eq f0 hp hP (emb p κ₀ K sK).1 h
  obtain ⟨T, Φ, a, b, c, d⟩ := bi p k Q hp hk F E j π κ sp ex P k₁ T₀ i ty kp L
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F k := {}
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F k, M.fixingSubgroup = π.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨π.range, π.range.isClosed_of_isOpen πo⟩⟩
  have fd := (InfiniteGalois.isOpen_iff_finite M).1 (by rw [hM]; exact πo)
  have hs : ∀ s, s ∈ π.range ↔ ∀ x ∈ M, s x = x := fun s => hM ▸ IntermediateField.mem_fixingSubgroup_iff _ _
  let π' : E →* (k ≃ₐ[M] k) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x =>
    AlgEquiv.ext_iff.1 (map_mul π a b) x
  have su : Function.Surjective π' := fun s =>
    let ⟨e, u⟩ := (hs (s.restrictScalars F)).2 fun x u => s.commutes ⟨x, u⟩
    ⟨e, AlgEquiv.ext fun x => DFunLike.congr_fun u x⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : k ≃ₐ[F] k | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  exact ⟨M, π', fd, fun _ _ => rfl, b ▸ fn p k Q hp hk M E j π' κ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p F M sp (IntermediateField.fg_of_noetherian ⊤))
    ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩ su P T Φ a c d⟩
theorem kn_of_ng_ks_ac_vg : NodalFibreWithGraph → EdgesStableAtSomePoint → ActionOnGraph → GraphVertexAtPlaceStatement → NodalCoreStatement := by
  intro ng ks ac vg p _ Y Z W K _ _ _ _ _ F D π a b c d e we h ns
  obtain ⟨V, hV, S, ar, ⟨k, G, k0, gd, mt, fo⟩, sb⟩ := ks p Y Z W (fun V v => ⟨we V v, nr_of_forall_mem fun x _ => h x⟩) (fun V S => Gd Z (W.De V) S)
    fun V v t ht => ng p Y Z _ (weightCriterion_lo_holds p Y Z W V v).1 (we V v) h (fun n => ns (ns_top_of_ns n)) W.X t ht
  have sb' : StabilizesCyclicConjugates Z G.c := fun x i => by
    obtain ⟨i', hi⟩ := mt.1.ge ⟨i, rfl⟩
    obtain ⟨l, q, m⟩ := sb x i'
    obtain ⟨l', hl⟩ := mt.1.le ⟨l, rfl⟩
    exact ⟨l', q, by rwa [hl, ← hi]⟩
  obtain ⟨a1, a2, -⟩ := ac p Y Z k G gd sb'
  have m : ∀ x z q, x * Z.j z * x⁻¹ ∈ (Cyc (q * z * q⁻¹)).map Z.j ↔ Z.κ x z ∈ Cyc (q * z * q⁻¹) := fun x z q => by
    rw [← (Z.inn x z).1]; exact Subgroup.mem_map_iff_mem Z.con.2.1
  refine ⟨k, G, k0, gd, fun z hz => ⟨fun ⟨U, u⟩ => fo z hz ⟨U, fun x _ y => (u x y).imp fun q => (m x z q).1⟩, fun ⟨i, hi⟩ => (a2 i z hi).imp fun U u x y => (u x trivial y).imp fun q => (m x z q).2⟩,
    fun x φ hφ => ?_, fun v => vg p Y Z W K F D π a b c d e V hV S k G v ar gd mt sb'⟩
  obtain rfl : φ = Z.κ x := MulEquiv.ext fun q => Z.con.2.1 ((hφ q).trans (Z.inn x q).1.symm)
  rw [cyclotomicCharacter_eq_padicCyclotomicChar_res W.X (W.π x) _ (d x), ← pr_eq_res_pi]
  exact a1 x (h x)
theorem nodalFibre_FN : SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion → NodalCoreStatement → SurfaceActionLimitTower.CurveOrGraphOfCurves := by
  intro fw kn p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π hp hC hs hpro hj hi hπ ho hk hu ⟨h, V, hV, w⟩
  refine (em (SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)).imp (fun n => ⟨n, fw p K Ω Q E F D g a b j π hp hC hs hpro hj hi hπ ho hk hu h ⟨V, hV, w⟩ n⟩) fun n => ⟨n, ?_⟩
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have := hC.2.2.2.1
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  let c : Qb p →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let _ : Algebra (Qb p) Ω := c.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => (c.commutes x).symm
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by
    have h1 := trdeg_add_eq ℚ_[p] (Qb p) (A := Ω)
    rwa [← trdeg_add_eq ℚ_[p] K (A := Ω), ← trdeg_add_eq K F (A := Ω), hC.2.1, trdeg_eq_zero (R := ℚ_[p]) (A := Qb p),
      trdeg_eq_zero (R := ℚ_[p]) (A := K), trdeg_eq_zero (R := F), zero_add, zero_add, add_zero] at h1
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have hq : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  let Z : Ac Y := { E := E, j := j, κ := κ, pr := X.res.comp ((galoisInclusionHom X F).comp π), con := ⟨hj, hi, (continuous_res_comp_galoisInclusionHom X F).comp hπ⟩,
                    inn := fun e q => ⟨hκ e q, by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hq, map_one, map_one]⟩ }
  obtain ⟨S, hS, hF⟩ := exists_finite_restrictScalars_eq_adjoin X F hC.1
  obtain ⟨h1, ⟨D', h2, h3⟩, h4⟩ := valuation_sub_lt_one_off_bad_places X F hF hC
  let W : UnramifiedBaseExtension Z :=
    { X := X, S := S, π := (galoisInclusionHom X F).comp π, D := D', P := {V | SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V}
      fin := ⟨hS, h2, h1⟩
      rng := ⟨Subgroup.ext fun s => by
        rw [mem_fx_iff_exists_galoisInclusionHom X F hF, ho.exists]; rfl, hk ▸ Subgroup.ext fun e => by
        simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff]; rfl, rfl⟩
      con := fun z => (isOpen_stabilizer_algEquiv F z).preimage hπ
      plc := fun V => ⟨h3 V, fun hV e => ⟨(pl_iff_pl_padic X K _).2 (Pl_smul_valuationSubring ((pl_iff_pl_padic X K _).1 hV.1) _), fun h => hV.2 (by
        convert h using 1
        ext x
        rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
        conv_rhs => rw [← (π e).commutes x]
        exact (apply_mem_smul_valuationSubring_iff (X := X)).symm)⟩⟩
      unr := fun V hV s h5 h6 => by
        obtain ⟨t, rfl⟩ := (mem_fx_iff_exists_galoisInclusionHom X F hF s).1 (Fx_le_Fx_of_subset Set.subset_union_left h5)
        obtain ⟨e, rfl, he⟩ := hu V hV t (h4 V hV.1 t (Fx_le_Fx_of_subset Set.subset_union_right h5) h6)
        exact ⟨e, rfl, MulEquiv.ext fun q => hi ((hκ e q).trans (mul_inv_eq_of_eq_mul (he q)))⟩ }
  have n1 := weightCriterion_n1_holds p Y Z W K F D π hC hπ ho (fun _ _ => rfl) (fun _ => Iff.rfl) hF (spectralNorm_eq_norm_const X K)
  have n2 := lb_N2 p Y Z W K F D π hC hπ ho (fun _ _ => rfl) (fun _ => Iff.rfl) hF (spectralNorm_eq_norm_const X K)
  exact kn p Y Z W K F D π hC hπ ho (fun _ _ => rfl) (fun _ => Iff.rfl) (fun V' hV' => weightCriterion_we_holds p Y Z W V hV V' hV' ((n2 V).1 w)) (n1.2.2.2.1 h) (mt n1.2.2.1.2 n)
end ProPGrothendieck.NodalFibres
