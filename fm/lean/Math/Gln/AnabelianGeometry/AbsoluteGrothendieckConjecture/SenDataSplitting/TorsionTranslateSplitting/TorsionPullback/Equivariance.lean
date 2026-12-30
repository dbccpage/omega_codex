import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.ActionCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Characters


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

section Fix

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

end Fix

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

section LeafAct

variable (Y : leafFunctionData S L)

end LeafAct

section ActA

variable {h : ℕ} (actA : OpenInertiaAction p (h))

theorem actA_hs (ρ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p actA ρ i j)) - 1)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, map_sub, constantCoeff_prod_padicBinomialPow, map_one, sub_self, map_zero]

def galoisPowerSeriesActionHom (ρ : padicInertiaSubgroup p) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (R := ℂ_[p]) (actA_hs actA ρ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ))

theorem galoisPowerSeriesActionHom_apply (ρ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) : galoisPowerSeriesActionHom actA ρ f = semilinearSeriesAction₂ p actA ρ f := by
  have hc : (fun I => ρ • coeff I f : padicComplexPowerSeries p h) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) f := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_map]
    rfl
  simp only [galoisPowerSeriesActionHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom, semilinearSeriesAction₂]
  rw [hc]

theorem inertiaAction_C (ρ : padicInertiaSubgroup p) (c : ℂ_[p]) : semilinearSeriesAction₂ p actA ρ (C c) = C (ρ • c) := by
  rw [← galoisPowerSeriesActionHom_apply, galoisPowerSeriesActionHom, RingHom.comp_apply, MvPowerSeries.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_C]
  rfl

theorem inertiaAction_X (ρ : padicInertiaSubgroup p) (i : Fin h) :
    semilinearSeriesAction₂ p actA ρ (X i) = MvPowerSeries.map (rankOneBaseCp p).ι (padicIntBinomialProduct (actA ρ (Pi.single i 1)) - 1) := by
  have h1 := semilinearSeriesAction_map_iota actA ρ (X i)
  rw [map_X] at h1
  rw [h1, openActionSubst_X]
  rfl

end ActA

variable (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
  {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]}

theorem constantCoeff_torsionCosetPullback (hq : preservesLattice q) (f : padicComplexPowerSeries p h) :
    constantCoeff (torsionCosetPullback O Y q ze f) = O.io (taylorCoeffAt (fun i => ze i - 1) f 0) := by
  rw [torsionCosetPullback_eq_subst, constantCoeff_subst_of_constantCoeff_eq_zero₂ (hasSubst_torsionCosetSubst O Y q ze hq) (constantCoeff_torsionCosetSubst O Y q ze hq),
    constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply, taylorSeriesAt_coeff]

theorem P_const_le (hq : preservesLattice q) {r : ℝ} (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    ‖constantCoeff (torsionCosetPullback O Y q ze f)‖ ≤ polyradiusGaussNorm (fun _ : Fin h => r) f := by
  rw [constantCoeff_torsionCosetPullback O Y hq, O.io_norm]
  have h1 := norm_taylorCoeffAt_le hr hz hf 0
  have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by rw [multiIndexTotalDegree_eq_sum]; simp
  rwa [h0, pow_zero, div_one] at h1

theorem torsionCosetPullback_equivariant {actA : OpenInertiaAction p (h)}
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖actA σ a i‖ ≤ 1)
    (hq : preservesLattice q) (hqe : ∀ ρ a, q (actA ρ a) = act' ρ (q a)) {n : ℕ}
    (hze : ∀ i, ze i ^ (p ^ n) = 1) (σ : G) (hσ : O.res σ ∈ inertiaCongruenceLevelSet p actA n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    Y.act σ (torsionCosetPullback O Y q ze f) = torsionCosetPullback O Y q ze (semilinearSeriesAction₂ p actA (O.res σ) f) := by
  classical
  set ρ := O.res σ with hρ
  set z : Fin h → ℂ_[p] := fun i => ze i - 1 with hzdef
  set io' : ℂ_[p] →+* Cp := O.io.comp (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) with hio'
  have hio'n : ∀ a, ‖io' a‖ = ‖a‖ := fun a => by
    rw [hio', RingHom.comp_apply, O.io_norm]
    exact (rankOneBaseCp p).isom ρ a
  have hfixz : ∀ i, ρ • z i = z i := fun i => by
    show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) (ze i - 1) = ze i - 1
    rw [map_sub, map_one]
    exact congrArg (· - 1) (smul_rootOfUnity_eq_of_isOneModPow₂ hze ρ hσ.1 i)
  have hio'z : ∀ i, io' (z i) = O.io (z i) := fun i => by
    rw [hio', RingHom.comp_apply]
    exact congrArg O.io (hfixz i)
  have hiosm : ∀ a : ℂ_[p], σ • O.io a = io' a := fun a => by
    rw [O.io_equiv]
    rfl
  have hmemA : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, semilinearSeriesAction₂ p actA ρ F ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    fun F hF => (semilinearSeriesAction_mem_gaussNorm_le actA hr0 hr1 ρ hF).1
  set φ1 : padicComplexPowerSeries p h → S.PS := fun F => Y.act σ (torsionCosetPullback O Y q ze F) with hφ1d
  set φ2 : padicComplexPowerSeries p h → S.PS := fun F => torsionCosetPullback O Y q ze (semilinearSeriesAction₂ p actA ρ F) with hφ2d
  have hφ1 : powerSeriesRingMapHyp r io' z φ1 :=
    { r_pos := hr0
      r_lt := hr1
      io_norm := hio'n
      add := fun F hF F' hF' => by
        simp only [hφ1d]
        rw [torsionCosetPullback_add hq hr0 hz hF hF', leaf_act_add]
      mul := fun F hF F' hF' => by
        simp only [hφ1d]
        rw [torsionCosetPullback_mul hq hr0 hz hF hF', leaf_act_mul]
      map_C := fun c => by
        simp only [hφ1d]
        rw [P_C hq, leaf_act_C, hiosm]
      const_le := fun F hF => by
        simp only [hφ1d]
        rw [constantCoeff_leaf_act, S.isom]
        exact P_const_le O Y hq hr0 hz hF
      z_eq := fun i => by
        simp only [hφ1d]
        rw [constantCoeff_leaf_act, constantCoeff_torsionCosetPullback O Y hq, hiosm]
        congr 1
        have := taylorShift_X hr0 hz i
        rw [← taylorSeriesAt_coeff, this, map_add, coeff_zero_C, coeff_zero_X, add_zero]
      z_le := hz }
  have hφ2 : powerSeriesRingMapHyp r io' z φ2 :=
    { r_pos := hr0
      r_lt := hr1
      io_norm := hio'n
      add := fun F hF F' hF' => by
        simp only [hφ2d]
        rw [← galoisPowerSeriesActionHom_apply, map_add, galoisPowerSeriesActionHom_apply, galoisPowerSeriesActionHom_apply,
          torsionCosetPullback_add hq hr0 hz (hmemA F hF) (hmemA F' hF')]
      mul := fun F hF F' hF' => by
        simp only [hφ2d]
        rw [← galoisPowerSeriesActionHom_apply, map_mul, galoisPowerSeriesActionHom_apply, galoisPowerSeriesActionHom_apply,
          torsionCosetPullback_mul hq hr0 hz (hmemA F hF) (hmemA F' hF')]
      map_C := fun c => by
        simp only [hφ2d]
        rw [inertiaAction_C, P_C hq]
        rfl
      const_le := fun F hF => by
        simp only [hφ2d]
        exact (P_const_le O Y hq hr0 hz (hmemA F hF)).trans
          (semilinearSeriesAction_mem_gaussNorm_le actA hr0 hr1 ρ hF).2
      z_eq := fun i => by
        simp only [hφ2d]
        rw [constantCoeff_torsionCosetPullback O Y hq, hio'z]
        congr 1
        have h1 := constantCoeff_translatedActionSeries actA n z (one_add_sub_one_pow_prime_pow_eq_one hze) ρ hσ i
        unfold translatedActionSeries at h1
        rw [map_sub, constantCoeff_C, sub_eq_zero, ← coeff_zero_eq_constantCoeff_apply,
          polydisc_tay_coeff] at h1
        have e := semilinearSeriesAction_map_iota actA ρ (X i)
        rw [map_X] at e
        rw [e]
        exact h1
      z_le := hz }
  have hX : ∀ i, φ1 (X i) = φ2 (X i) := by
    intro i
    set a : padicRationalSpace p h := actA ρ (Pi.single i 1) with ha
    have haL : a ∈ padicIntLattice p h := hA ρ _ (single_norm i)
    have hsubX : openActionSubst p actA ρ (X i) = padicIntBinomialProduct a - 1 := by
      rw [openActionSubst_X]
      rfl
    have hEa : evalAtTorsion hze (padicIntBinomialProduct a) = ze i := by
      have h1 := constantCoeff_translatedActionSeries actA n z (one_add_sub_one_pow_prime_pow_eq_one hze) ρ hσ i
      unfold translatedActionSeries at h1
      rw [map_sub, constantCoeff_C, sub_eq_zero, ← coeff_zero_eq_constantCoeff_apply,
        polydisc_tay_coeff, ← evalAtTorsion_apply hze, hsubX, map_sub, map_one] at h1
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, hzdef]
      ring
    have hb : S.act σ (cg_b O q i) = latticeMapCast O q a := by
      rw [cg_b, O.act_eq, ← hqe]
      rfl
    have hbm := b_lat O hq i
    simp only [hφ1d, hφ2d]
    rw [P_X hq hr0 hz i, inertiaAction_X, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafFunctionData_act_sub, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafFunctionData_act_one,
      leaf_act_mul, leaf_act_C, Y.act_unit₂ σ _ hbm, hb, O.io_equiv,
      show ρ • ze i = ze i from smul_rootOfUnity_eq_of_isOneModPow₂ hze ρ hσ.1 i, map_sub, map_one,
      torsionCosetPullback_sub hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate _ hr0.le hr1) (Subring.one_mem _),
      torsionCosetPullback_one hq, ← pullZ_eq, torsionCosetPullback_binomialProduct O Y hq hze haL, hEa]
  ext J
  have e1 := coeff_map_eq_sum_taylorCoeffAt hφ1 hf J
  have e2 := coeff_map_eq_sum_taylorCoeffAt hφ2 hf J
  show coeff J (φ1 f) = coeff J (φ2 f)
  rw [e1, e2]
  simp only [hX]

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
