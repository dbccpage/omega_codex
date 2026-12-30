import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.PadicGaloisTowers.Top MvPowerSeries Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def cyclotomicCharPadic : padicInertiaSubgroup p →* ℚ_[p]ˣ :=
  (Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom).comp (inertiaCyclotomicChar p)

variable (p) in
def cyclotomicCharZpowPadic (w : ℤ) : padicInertiaSubgroup p →* ℚ_[p]ˣ :=
  (Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom).comp
    ((zpowGroupHom w).comp (inertiaCyclotomicChar p))

theorem smulOfUnit_padic_apply (u : ℚ_[p]ˣ) (x : ℚ_[p]) : LinearEquiv.smulOfUnit u x = (u : ℚ_[p]) * x := rfl

variable (p) in
def diagCyclotomicAction (w : ℤ) : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2) where
  toFun σ := LinearEquiv.piCongrRight fun i : Fin 2 =>
    LinearEquiv.smulOfUnit (if i = 0 then cyclotomicCharPadic p σ else cyclotomicCharZpowPadic p w σ)
  map_one' := by
    ext a i
    fin_cases i <;> simp [smulOfUnit_padic_apply]
  map_mul' := by
    intro σ τ
    ext a i
    fin_cases i <;> simp [smulOfUnit_padic_apply, mul_assoc]

theorem isDiagCyclotomicAction_diagCyclotomicAction (w : ℤ) : isDiagCyclotomicAction p w (diagCyclotomicAction p w) := by
  intro σ a
  ext i
  fin_cases i <;> rfl

theorem existsDiagCyclotomicAction_holds : existsDiagCyclotomicAction := fun p _ w => ⟨diagCyclotomicAction p w, isDiagCyclotomicAction_diagCyclotomicAction w⟩

theorem existsBaseLatticeGenerator_holds : existsBaseLatticeGenerator := by
  intro p _
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro i
    simp
  rotate_left
  · rw [W4Base.be]
    erw [Fin.sum_univ_one]
    show AbsoluteGrothendieck.LeafBundles.LeafBundleExample.rankOneCoordinateHom _ (fun _ => 1) * 1 = 1
    rw [AbsoluteGrothendieck.LeafBundles.LeafBundleExample.rankOneCoordinateHom_apply, mul_one, map_one]
  · intro b hb
    have hh : (rankOneTateTwistBase p).h = 1 := rfl
    let i0 : Fin (rankOneTateTwistBase p).h := ⟨0, by rw [hh]; exact Nat.one_pos⟩
    have hb0 : ‖b i0‖ ≤ 1 := by simpa using hb i0
    refine ⟨⟨b i0, hb0⟩, ?_⟩
    funext i
    have h1 : (i : ℕ) < 1 := lt_of_lt_of_eq i.2 hh
    have hi : i = i0 := Fin.ext (by simp only [i0]; omega)
    subst hi
    simp

theorem sub_hasSubst (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) (σ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin 2 => (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1 : Fin 2 → padicIntMvPowerSeries p 2) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [map_sub, map_prod]
    simp [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one]

theorem actionSubst_one (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) (σ : padicInertiaSubgroup p) :
    latticeActionSubst p act σ 1 = 1 :=
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_subst_one (sub_hasSubst act σ)

theorem actionSubst_zero (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) (σ : padicInertiaSubgroup p) :
    latticeActionSubst p act σ 0 = 0 := by
  unfold latticeActionSubst
  rw [← coe_substAlgHom (sub_hasSubst act σ), map_zero]

theorem actA_hasSubst (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) (σ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin 2 =>
      MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1) : Fin 2 → padicComplexPowerSeries p 2) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, map_sub, map_prod]
    simp [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one]

theorem actA_zero (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) (σ : padicInertiaSubgroup p) :
    inertiaPowerSeriesAction p act σ 0 = 0 := by
  unfold inertiaPowerSeriesAction
  have h0 : (fun I => σ • coeff I (0 : padicComplexPowerSeries p 2) : padicComplexPowerSeries p 2) = 0 := by
    funext I
    simp only [map_zero]
    exact smul_zero σ
  rw [h0, ← coe_substAlgHom (actA_hasSubst act σ)]
  exact map_zero _

theorem twistEuler_one (w : ℤ) : twistEuler p w 1 = 0 := by
  simp [twistEuler]

theorem twistEuler_zero (w : ℤ) : twistEuler p w 0 = 0 := by
  simp [twistEuler]

theorem UA_const_one (σ : padicInertiaSubgroup p) :
    cocycleOverPadicComplex p (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2))) σ = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem polyradiusGaussNorm_zero_series {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (rh : Fin g → ℝ) :
    polyradiusGaussNorm rh (0 : MvPowerSeries (Fin g) C') = 0 :=
  MvPowerSeries.gaussNorm_zero _ _ norm_zero

theorem one_data (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) :
    isTwistSenData p w act (⊤ : Subgroup (padicInertiaSubgroup p)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2))) 0 0 0 := by
  refine ⟨isOpen_univ, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ _ τ _
    rw [Matrix.map_one _ (actionSubst_zero act σ) (actionSubst_one act σ), mul_one]
  · intro k
    refine Filter.Eventually.of_forall fun σ _ i j => ?_
    rw [sub_self]
    exact zero_mem _
  · intro r _ i j
    exact zero_mem _
  · intro n _ i j
    show polyradiusGaussNorm _ (0 : padicComplexPowerSeries p 2) ≤ _
    rw [polyradiusGaussNorm_zero_series]
    positivity
  · intro σ _
    rw [UA_const_one, Matrix.map_zero _ (actA_zero act σ), mul_zero, zero_mul, add_zero]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.map_apply, twistEuler_one]

theorem dA_eq_of_leafFunctionData {L1 L2 : LeafData (rankOneTateTwistBase p)} (Y1 : leafFunctionData (rankOneTateTwistBase p) L1)
    (Y2 : leafFunctionData (rankOneTateTwistBase p) L2) (n : ℕ) (x : (rankOneTateTwistBase p).Ainf) :
    Y1.dA n x = Y2.dA n x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single a f =>
    have hm : (Ideal.Quotient.mk (Ideal.span (rankOneTateTwistBase p).rel)) (AddMonoidAlgebra.single a f) =
        (rankOneTateTwistBase p).mono a f := rfl
    rw [hm, Y1.levelDeriv_monomial, Y2.levelDeriv_monomial]

theorem taylorCoeffAt_one_eq_one (z : Fin 2 → ℂ_[p]) :
    (fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt z (1 : padicComplexPowerSeries p 2) I : padicComplexPowerSeries p 2) = (1 : MvPowerSeries (Fin 2) ℂ_[p]) := by
  funext I
  change _ = MvPowerSeries.coeff I (1 : MvPowerSeries (Fin 2) ℂ_[p])
  unfold AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt
  rw [tsum_eq_single 0]
  · rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one, if_pos rfl, one_mul]
    by_cases hI : I = 0
    · subst hI
      simp
    · rw [if_neg hI]
      obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
        by_contra h
        push Not at h
        exact hI (Finsupp.ext h)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  · intro J hJ
    rw [MvPowerSeries.coeff_one, if_neg hJ, zero_mul]

theorem taylorCoeffAt_zero_eq_zero (z : Fin 2 → ℂ_[p]) :
    (fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt z (0 : padicComplexPowerSeries p 2) I : padicComplexPowerSeries p 2) = 0 := by
  funext I
  unfold AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt
  simp only [map_zero, zero_mul, tsum_zero]
  rfl

theorem pull_hasSubst {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L)
    (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) (ha : a0 ∈ (rankOneTateTwistBase p).lat 0) :
    HasSubst (![Yl.ua a0 - 1, 0] : Fin 2 → (rankOneTateTwistBase p).PS) :=
  hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i
    · simp [Yl.unit_constantCoeff a0 ha]
    · simp

theorem leafPullback_one {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L)
    (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) (ha : a0 ∈ (rankOneTateTwistBase p).lat 0) (ze : ℂ_[p]) :
    leafPullback p Yl a0 ze 1 = 1 := by
  unfold leafPullback
  rw [taylorCoeffAt_one_eq_one]
  exact AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_subst_one (pull_hasSubst Yl a0 ha)

theorem leafPullback_zero {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L)
    (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) (ha : a0 ∈ (rankOneTateTwistBase p).lat 0) (ze : ℂ_[p]) :
    leafPullback p Yl a0 ze 0 = 0 := by
  unfold leafPullback
  rw [taylorCoeffAt_zero_eq_zero, ← coe_substAlgHom (pull_hasSubst Yl a0 ha)]
  exact map_zero _

theorem diagCyclotomicAction_zero {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L) (σ : padicInertiaSubgroup p) :
    Yl.act σ 0 = 0 := by
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply]
  exact map_zero _

theorem diagCyclotomicAction_one {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L) (σ : padicInertiaSubgroup p) :
    Yl.act σ 1 = 1 := by
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply]
  exact map_one _

theorem jt_zero_of_le {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ)
    (hn : L.n0 ≤ n) : Yl.jt n 0 = 0 := by
  have h := Yl.jt_add n hn 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  linear_combination -h

variable (p) in
def trivialSenData (hp3 : 3 ≤ p) {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) :
    senModuleData (rankOneTateTwistBase p) L Yl where
  R := 1
  H := AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n
  H_open := AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n
  T := 0
  T_mem := fun _ _ _ _ => zero_mem _
  U := fun _ => 1
  U_int := fun _ _ i j => by
    fin_cases i; fin_cases j
    exact one_mem _
  U_one := rfl
  U_mul := fun σ _ τ _ => by
    rw [Matrix.map_one _ (diagCyclotomicAction_zero Yl σ) (diagCyclotomicAction_one Yl σ), mul_one]
  U_cont := fun _ _ ε hε => Filter.Eventually.of_forall fun _ _ i j => by
    rw [sub_self]
    exact (polyradiusGaussNorm_zero_series _).trans_le hε.le
  U_sen := fun σ _ => by
    rw [Matrix.map_zero _ (diagCyclotomicAction_zero Yl σ), mul_zero, zero_mul, add_zero]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.map_apply]
  n1 := max L.n0 (multFormalGroupData p hp3).n0
  n1_le := le_max_left _ _
  c := 0
  T_bound := fun n' hn' i j => by
    show (rankOneTateTwistBase p).snorm (Yl.jt n' 0) ≤ _
    have hn0 : L.n0 ≤ n' := (le_max_left _ _).trans hn'
    refine (Yl.levelRestriction_norm n' hn0 0 (zero_mem _)).trans ?_
    rw [polyradiusGaussNorm_zero_series]
    positivity
  J := fun n' hn' χ hχ => by
    refine ⟨1, isUnit_one, ∅, ?_⟩
    have hn0 : L.n0 ≤ n' := (le_max_left _ _).trans hn'
    have ht : taylorExpansionAtChar (rankOneTateTwistBase p) χ (Yl.jt n' 0) = 0 := by
      rw [jt_zero_of_le Yl n' hn0, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom _ χ hχ]
      exact map_zero _
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.map_apply, W4Base.E, ht]
  C0 := p
  dA_snorm_le := fun n' hn' x hx => by
    rw [dA_eq_of_leafFunctionData Yl (multFormalGroupFunctions p hp3)]
    exact AbsoluteGrothendieck.SenOperatorRankOne.A.norm_invariant_deriv_le_mul p hp3 n' ((le_max_right _ _).trans hn') x hx

theorem trivialDataExample_holds : trivialDataExample := by
  intro p _ hp3 w act _
  refine ⟨one_data w act, ?_⟩
  intro a0 hg L Yl n ze _
  refine ⟨trivialSenData p hp3 Yl n, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · ext σ
    exact ⟨fun h => ⟨Subgroup.mem_top _, h⟩, fun h => h.2⟩
  · intro σ _ i j
    fin_cases i; fin_cases j
    rw [UA_const_one]
    simp [leafPullback_one Yl a0 hg.1, trivialSenData]
  · intro i j
    fin_cases i; fin_cases j
    simp [leafPullback_zero Yl a0 hg.1, trivialSenData]
  · obtain ⟨C, C', N, hR, -⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModuleLeafTheoremCp_holds p hp3 L Yl (trivialSenData p hp3 Yl n)
    exact ⟨C, C', N, hR⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
