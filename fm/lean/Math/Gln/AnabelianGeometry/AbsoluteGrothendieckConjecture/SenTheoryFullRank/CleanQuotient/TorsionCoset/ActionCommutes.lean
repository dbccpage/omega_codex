import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Character
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorIdentity

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

section Fix

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem smul_rootOfUnity_eq_of_isOneModPow₂ {n : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) (i : Fin h) : σ • ze i = ze i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ze i = 1 := by simpa using hze i
    rw [this]
    exact map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  · have h1 := a_fix_z (z := fun i => ze i - 1) hn (one_add_sub_one_pow_prime_pow_eq_one hze) σ hσ i
    have h2 : (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (ze i - 1) = ze i - 1 := h1
    rw [map_sub, map_one] at h2
    exact sub_left_injective h2

end Fix

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

section LeafAct

variable (Y : leafFunctionData S L)

theorem act_X_const (σ : G) (i : Fin S.g) : constantCoeff (Y.act σ (X i)) = 0 := by
  show constantCoeff (Y.act σ ((⟨X i, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_X_int i⟩ : S.integralPowerSeries) : S.PS)) = 0
  rw [Y.act_int]
  exact L.actR_X σ _ (constantCoeff_X i)

theorem leaf_act_add (σ : G) (F F' : S.PS) : Y.act σ (F + F') = Y.act σ F + Y.act σ F' := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ (F + F'), AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F,
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F', map_add, subst_add (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)]

theorem leaf_act_mul (σ : G) (F F' : S.PS) : Y.act σ (F * F') = Y.act σ F * Y.act σ F' := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ (F * F'), AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F,
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F', map_mul, subst_mul (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)]

theorem leaf_act_C (σ : G) (c : Cp) : Y.act σ (C c) = C (σ • c) := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ, MvPowerSeries.map_C, subst_C]
  rfl

theorem constantCoeff_leaf_act (σ : G) (F : S.PS) : constantCoeff (Y.act σ F) = σ • constantCoeff F := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ, constantCoeff_subst_of_constantCoeff_eq_zero₂ (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)
    (act_X_const Y σ), constantCoeff_map]
  rfl

end LeafAct

section ActA

variable {h : ℕ} (actA : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))

theorem hasSubst_inertia_act_variables (ρ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p actA ρ i j)) - 1)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, map_sub, constantCoeff_prod_padicBinomialPow, map_one, sub_self, map_zero]

def powerSeriesActionHom (ρ : padicInertiaSubgroup p) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (R := ℂ_[p]) (hasSubst_inertia_act_variables actA ρ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ))

theorem powerSeriesActionHom_apply (ρ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) : powerSeriesActionHom actA ρ f = inertiaPowerSeriesAction p actA ρ f := by
  have hc : (fun I => ρ • coeff I f : padicComplexPowerSeries p h) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) f := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_map]
    rfl
  simp only [powerSeriesActionHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom, inertiaPowerSeriesAction]
  rw [hc]

theorem inertia_act_C (ρ : padicInertiaSubgroup p) (c : ℂ_[p]) : inertiaPowerSeriesAction p actA ρ (C c) = C (ρ • c) := by
  rw [← powerSeriesActionHom_apply, powerSeriesActionHom, RingHom.comp_apply, MvPowerSeries.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_C]
  rfl

theorem inertia_act_X (ρ : padicInertiaSubgroup p) (i : Fin h) :
    inertiaPowerSeriesAction p actA ρ (X i) = MvPowerSeries.map (rankOneBaseCp p).ι (padicIntBinomialProduct (actA ρ (Pi.single i 1)) - 1) := by
  have h1 := a_actA_emb actA ρ (X i)
  rw [map_X] at h1
  rw [h1, sub_subX]
  rfl

end ActA

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]}

theorem constantCoeff_torsionPullbackCp (hq : preservesLattice q) (f : padicComplexPowerSeries p h) :
    constantCoeff (torsionPullbackCp O Y q ze f) = O.io (taylorCoeffAt (fun i => ze i - 1) f 0) := by
  rw [torsionPullbackCp_eq_subst, constantCoeff_subst_of_constantCoeff_eq_zero₂ (hasSubst_torsionSubstVar O Y q ze hq) (constantCoeff_torsionSubstVar O Y q ze hq),
    constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply, taylorSeriesAt_coeff]

theorem norm_constantCoeff_torsionPullbackCp_le (hq : preservesLattice q) {r : ℝ} (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    ‖constantCoeff (torsionPullbackCp O Y q ze f)‖ ≤ polyradiusGaussNorm (fun _ : Fin h => r) f := by
  rw [constantCoeff_torsionPullbackCp O Y hq, O.io_norm]
  have h1 := norm_taylorCoeffAt_le hr hz hf 0
  have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by rw [multiIndexTotalDegree_eq_sum]; simp
  rwa [h0, pow_zero, div_one] at h1

theorem act_torsionPullbackCp {actA : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖actA σ a i‖ ≤ 1)
    (hq : preservesLattice q) (hqe : ∀ ρ a, q (actA ρ a) = act' ρ (q a)) {n : ℕ}
    (hze : ∀ i, ze i ^ (p ^ n) = 1) (σ : G) (hσ : O.res σ ∈ congruenceLevelSet p actA n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    Y.act σ (torsionPullbackCp O Y q ze f) = torsionPullbackCp O Y q ze (inertiaPowerSeriesAction p actA (O.res σ) f) := by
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
  have hmemA : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, inertiaPowerSeriesAction p actA ρ F ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    fun F hF => (a_actA_mem actA hr0 hr1 ρ hF).1
  set φ1 : padicComplexPowerSeries p h → S.PS := fun F => Y.act σ (torsionPullbackCp O Y q ze F) with hφ1d
  set φ2 : padicComplexPowerSeries p h → S.PS := fun F => torsionPullbackCp O Y q ze (inertiaPowerSeriesAction p actA ρ F) with hφ2d
  have hφ1 : powerSeriesRingMapHyp r io' z φ1 :=
    { r_pos := hr0
      r_lt := hr1
      io_norm := hio'n
      add := fun F hF F' hF' => by
        simp only [hφ1d]
        rw [torsionPullbackCp_add hq hr0 hz hF hF', leaf_act_add]
      mul := fun F hF F' hF' => by
        simp only [hφ1d]
        rw [torsionPullbackCp_mul hq hr0 hz hF hF', leaf_act_mul]
      map_C := fun c => by
        simp only [hφ1d]
        rw [torsionPullbackCp_C hq, leaf_act_C, hiosm]
      const_le := fun F hF => by
        simp only [hφ1d]
        rw [constantCoeff_leaf_act, S.isom]
        exact norm_constantCoeff_torsionPullbackCp_le O Y hq hr0 hz hF
      z_eq := fun i => by
        simp only [hφ1d]
        rw [constantCoeff_leaf_act, constantCoeff_torsionPullbackCp O Y hq, hiosm]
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
        rw [← powerSeriesActionHom_apply, map_add, powerSeriesActionHom_apply, powerSeriesActionHom_apply,
          torsionPullbackCp_add hq hr0 hz (hmemA F hF) (hmemA F' hF')]
      mul := fun F hF F' hF' => by
        simp only [hφ2d]
        rw [← powerSeriesActionHom_apply, map_mul, powerSeriesActionHom_apply, powerSeriesActionHom_apply,
          torsionPullbackCp_mul hq hr0 hz (hmemA F hF) (hmemA F' hF')]
      map_C := fun c => by
        simp only [hφ2d]
        rw [inertia_act_C, torsionPullbackCp_C hq]
        rfl
      const_le := fun F hF => by
        simp only [hφ2d]
        exact (norm_constantCoeff_torsionPullbackCp_le O Y hq hr0 hz (hmemA F hF)).trans
          (a_actA_mem actA hr0 hr1 ρ hF).2
      z_eq := fun i => by
        simp only [hφ2d]
        rw [constantCoeff_torsionPullbackCp O Y hq, hio'z]
        congr 1
        have h1 := sub_psi_const actA n z (one_add_sub_one_pow_prime_pow_eq_one hze) ρ hσ i
        unfold shiftedActionSeries at h1
        rw [map_sub, constantCoeff_C, sub_eq_zero, ← coeff_zero_eq_constantCoeff_apply,
          polydisc_tay_coeff] at h1
        have e := a_actA_emb actA ρ (X i)
        rw [map_X] at e
        rw [e]
        exact h1
      z_le := hz }
  have hX : ∀ i, φ1 (X i) = φ2 (X i) := by
    intro i
    set a : padicRationalSpace p h := actA ρ (Pi.single i 1) with ha
    have haL : a ∈ padicIntLattice p h := hA ρ _ (single_norm i)
    have hsubX : latticeActionSubst p actA ρ (X i) = padicIntBinomialProduct a - 1 := by
      rw [sub_subX]
      rfl
    have hEa : evalAtTorsion hze (padicIntBinomialProduct a) = ze i := by
      have h1 := sub_psi_const actA n z (one_add_sub_one_pow_prime_pow_eq_one hze) ρ hσ i
      unfold shiftedActionSeries at h1
      rw [map_sub, constantCoeff_C, sub_eq_zero, ← coeff_zero_eq_constantCoeff_apply,
        polydisc_tay_coeff, ← evalAtTorsion_apply hze, hsubX, map_sub, map_one] at h1
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, hzdef]
      ring
    have hb : S.act σ (quotientBasisImage O q i) = quotientLatticeImage O q a := by
      rw [quotientBasisImage, O.act_eq, ← hqe]
      rfl
    have hbm := quotientBasisImage_lat O hq i
    simp only [hφ1d, hφ2d]
    rw [torsionPullbackCp_X hq hr0 hz i, inertia_act_X, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafFunctionData_act_sub, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafFunctionData_act_one,
      leaf_act_mul, leaf_act_C, Y.act_unit₂ σ _ hbm, hb, O.io_equiv,
      show ρ • ze i = ze i from smul_rootOfUnity_eq_of_isOneModPow₂ hze ρ hσ.1 i, map_sub, map_one,
      torsionPullbackCp_sub hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate _ hr0.le hr1) (Subring.one_mem _),
      torsionPullbackCp_one hq, ← torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_binomialProduct O Y hq hze haL, hEa]
  ext J
  have e1 := coeff_map_eq_sum_taylorCoeffAt hφ1 hf J
  have e2 := coeff_map_eq_sum_taylorCoeffAt hφ2 hf J
  show coeff J (φ1 f) = coeff J (φ2 f)
  rw [e1, e2]
  simp only [hX]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
