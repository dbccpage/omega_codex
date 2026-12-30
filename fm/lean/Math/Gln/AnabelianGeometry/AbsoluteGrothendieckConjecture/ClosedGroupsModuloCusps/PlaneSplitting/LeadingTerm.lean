import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.WedgeEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.ClosedDiscConvergence

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
open AbsoluteGrothendieck.L0 (IsHolomorphicOverRadius ThetaConnection Conv es IsEig)
open AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Fn AbsoluteGrothendieck.ConstantClassPlane.Rho Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}

def auxiliaryCompatibilityDatum (k : ℕ) : PS 1 CC →+ PowerSeries CC where
  toFun f := PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
def lg0 : PS 1 CC →+* PowerSeries CC := (ConstantClassPlane.restrictYZero (K := CC)).comp (twoVariableSeriesEquivPlane (K := CC)).toRingHom

theorem coeff_secondVariableCoeff (k n : ℕ) (f : PS 1 CC) : PowerSeries.coeff n (auxiliaryCompatibilityDatum k f) =
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) f := by
  simp only [auxiliaryCompatibilityDatum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]

theorem secondVariableCoeff_zero (f : PS 1 CC) : auxiliaryCompatibilityDatum 0 f = lg0 f := by
  ext n
  rw [coeff_secondVariableCoeff, ← planeCoeff_twoVariableSeriesEquivPlane]
  simp [lg0, ConstantClassPlane.restrictYZero, ConstantClassPlane.co]

theorem secondVariableCoeff_mul (k : ℕ) (f g : PS 1 CC) :
    auxiliaryCompatibilityDatum k (f * g) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, auxiliaryCompatibilityDatum q.1 f * auxiliaryCompatibilityDatum q.2 g := by
  ext n
  have e : ∀ (k n : ℕ) (f : PS 1 CC), PowerSeries.coeff n (auxiliaryCompatibilityDatum k f) =
      PowerSeries.coeff k (PowerSeries.coeff n (twoVariableSeriesEquivPlane f)) := fun k n f => (coeff_secondVariableCoeff k n f).trans (planeCoeff_twoVariableSeriesEquivPlane f n k).symm
  simp only [map_sum, PowerSeries.coeff_mul, e, map_mul]
  exact Finset.sum_comm

theorem secondVariableCoeff_mul_of_lower_eq_zero {k : ℕ} (f : PS 1 CC) {g : PS 1 CC} (hg : ∀ j < k, auxiliaryCompatibilityDatum j g = 0) :
    auxiliaryCompatibilityDatum k (f * g) = lg0 f * auxiliaryCompatibilityDatum k g := by
  rw [secondVariableCoeff_mul, Finset.sum_eq_single (0, k), secondVariableCoeff_zero]
  · intro q hq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [hg q.2 (by by_contra hh; exact hne (Prod.ext (by simp; omega) (by simp; omega))), mul_zero]
  · simp

theorem lgc_Eu_eq_X_mul_derivative (k : ℕ) (f : PS 1 CC) :
    auxiliaryCompatibilityDatum k (WeightedEulerOperator ![1, 0] f) = PowerSeries.X * PowerSeries.derivative (R := CC) (auxiliaryCompatibilityDatum k f) := by
  ext n
  rw [coeff_secondVariableCoeff, coeff_seriesEuler, ← coeff_secondVariableCoeff]
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

theorem secondVariableCoeff_exp (k : ℕ) (y : Fin 2 → CC) :
    auxiliaryCompatibilityDatum k (ex y : PS 1 CC) = es (y 0) * PowerSeries.C (y 1 ^ k / (k.factorial : CC)) := by
  ext n
  rw [coeff_secondVariableCoeff, coeff_expSeries, PowerSeries.coeff_mul_C]
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem convergent_secondVariableCoeff (hr : ∀ i, 0 < r i) (k : ℕ) {g : PS 1 CC} (hg : MvPowerSeries.IsRestricted r g) :
    Conv (r 0) (auxiliaryCompatibilityDatum k g) := by
  unfold MvPowerSeries.IsRestricted at hg
  have inj : Function.Injective fun n : ℕ => (Finsupp.single 0 n + Finsupp.single 1 k : Fin 2 →₀ ℕ) :=
    fun a b hab => by simpa using DFunLike.congr_fun hab 0
  have := (hg.comp inj.tendsto_cofinite).mul_const (r 1 ^ k)⁻¹
  rw [zero_mul, Nat.cofinite_eq_atTop] at this
  refine this.congr fun n => ?_
  have h1 := (pow_pos (hr 1) k).ne'
  simp only [Function.comp, finsupp_prod_pow_eq_prod, coeff_secondVariableCoeff, Fin.prod_univ_succ]
  simp
  field_simp

theorem holomorphic_secondVariableCoeff (hr : ∀ i, 0 < r i) (k : ℕ) {f : PS 1 CC} (hf : f ∈ CharacterSumFunctions β Set.univ r) :
    IsHolomorphicOverRadius (β 0) (r 0) (auxiliaryCompatibilityDatum k f) := by
  obtain ⟨K, T, g, -, rfl, hg⟩ := hf
  refine ⟨T, fun a => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
    PowerSeries.C (β 1 a ^ q.1 / (q.1.factorial : CC)) * auxiliaryCompatibilityDatum q.2 (g a), ?_, fun a ha => ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [secondVariableCoeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [br, secondVariableCoeff_exp, mul_assoc]
  · exact fn_conv_sum (hr 0).le _ _ fun q _ => fn_conv_mul (hr 0).le (fn_conv_C _) (convergent_secondVariableCoeff hr _ (hg a ha).1)

theorem secondVariableConstantCoeff_C_mul_X (y : CC) : lg0 (MvPowerSeries.C y * MvPowerSeries.X 0 : PS 1 CC) = PowerSeries.C y * PowerSeries.X := by
  simp [lg0, twoVariableSeriesEquivPlane_spec.2.1, twoVariableSeriesEquivPlane_spec.2.2.1, ConstantClassPlane.restrictYZero, ConstantClassPlane.kC]

theorem exists_wedge_eigenvalue_near_of_leading_term (hio : ∀ a, ‖io a‖ = ‖a‖) (lin : DiscClassDeformation.Lin io β) (hG : Gen β r)
    {T : Matrix (Fin R) (Fin R) (PS 1 CC)} {la : PS 1 CC} {d ρ : Fin R → PS 1 CC} (hla : lg0 la = 0)
    {T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hρ : (fun i => lg0 (ρ i)) ≠ 0)
    (h1 : ∀ v, (fun i => lg0 (d i)) ⬝ᵥ v = 0 → ∃ e : PowerSeries CC, T' *ᵥ v - T.map lg0 *ᵥ v = e • fun i => lg0 (ρ i))
    (h2 : T' *ᵥ (fun i => lg0 (ρ i)) = T.map lg0 *ᵥ fun i => lg0 (ρ i)) (hd : (Matrix.of w).det ≠ 0)
    (hw : ∀ i, IsEig (β 0) T' (x i) (w i)) {y : CC} {ε : Fin R → Fin R → PS 1 CC} (h0 : ε ≠ 0)
    (hh : ∀ i j, ε i j ∈ CharacterSumFunctions β Set.univ r) (hK : lgK d ρ ε)
    (he : ∀ i j, WeightedEulerOperator ![1, 0] (ε i j) + lgA T (la - 2) ε i j = MvPowerSeries.C y * MvPowerSeries.X 0 * ε i j) :
    ∃ i j a, r 0 * ‖y - (x i + x j) - β 0 a‖ ≤ expConvergenceRadius p := by
  classical
  have hex : ∃ k i j, auxiliaryCompatibilityDatum k (ε i j) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine h0 (funext fun i => funext fun j => MvPowerSeries.ext fun I => ?_)
    have := congrArg (PowerSeries.coeff (I 0)) (hn (I 1) i j)
    rw [coeff_secondVariableCoeff, show Finsupp.single 0 (I 0) + Finsupp.single 1 (I 1) = I by
      ext l; fin_cases l <;> simp] at this
    simpa using this
  have hlow : ∀ i j, ∀ l < Nat.find hex, auxiliaryCompatibilityDatum l (ε i j) = 0 := fun i j l hl => by
    by_contra hn
    exact Nat.find_min hex hl ⟨i, j, hn⟩
  have hm : ∀ f i j, auxiliaryCompatibilityDatum (Nat.find hex) (f * ε i j) = lg0 f * auxiliaryCompatibilityDatum (Nat.find hex) (ε i j) :=
    fun f i j => secondVariableCoeff_mul_of_lower_eq_zero f (hlow i j)
  have hK0 : lgK (fun i => lg0 (d i)) (fun i => lg0 (ρ i)) fun i j => auxiliaryCompatibilityDatum (Nat.find hex) (ε i j) :=
    ⟨fun i j => by rw [← map_add, hK.1, map_zero], fun i j k => by
      have := congrArg (auxiliaryCompatibilityDatum (Nat.find hex)) (hK.2.1 i j k)
      simp only [map_add, mul_comm (ε _ _), hm, map_zero] at this
      linear_combination this, fun j => by
      simpa only [map_sum, hm, map_zero] using congrArg (auxiliaryCompatibilityDatum (Nat.find hex)) (hK.2.2 j)⟩
  refine wedge_eigenvalue_near_on_line hio (lin 0) (hG 0).1 (hG 0).2.1 (hG 0).2.2 (T := T') hd
    (fun i l => ⟨(hw i).1 l _ (hG 0).1, (hw i).2 l⟩) (Nat.find_spec hex)
    (fun i j => holomorphic_secondVariableCoeff (fun i => (hG i).1) _ (hh i j)) fun i j => ?_
  rw [wedgeOperator_congr _ hρ h1 h2 hK0]
  have := congrArg (auxiliaryCompatibilityDatum (Nat.find hex)) (he i j)
  simp only [lgA, map_add, map_sum, hm, lgc_Eu_eq_X_mul_derivative, secondVariableConstantCoeff_C_mul_X, map_sub, hla, map_ofNat, zero_sub] at this
  exact this

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
