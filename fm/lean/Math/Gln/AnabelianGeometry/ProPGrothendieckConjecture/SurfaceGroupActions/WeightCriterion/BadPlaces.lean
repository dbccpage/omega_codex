import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
theorem lb_N0 : PlaceValuesAndConjugacy → N0 := by
  intro _ T hT p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π hp hC hs hpro hj hi hπ ho hk hu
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
  exact hT p Y Z W K F D π hC hπ ho (fun _ _ => rfl) (fun _ => Iff.rfl) hF (spectralNorm_eq_norm_const X K)
end ProPGrothendieck.SurfaceActionWeightCriterion
