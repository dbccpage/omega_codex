import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GaussNorms.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.MatrixOrderOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CoefficientFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices Polynomial
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem evA_zA_eq_ev {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : evA p ζ (zA p f) = ev p ζ f := by
  rw [← AbsoluteGrothendieck.TransportRankOne.Cof.evZ_iA_eq_ev, iA_eq_zA]
  exact AbsoluteGrothendieck.TransportRankOne.Res.constantCoeff_shift₂ ζ _
def openDiscEvalHom {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : openDiscConvergentSubring p h →+* ℂ_[p] :=
  MvPowerSeries.constantCoeff.comp (openDiscShiftRingHom hζ)
theorem openDiscEvalHom_apply {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (f : openDiscConvergentSubring p h) : openDiscEvalHom hζ f = evA p ζ f := rfl
theorem matrix_mul_mem_and_map_eval_mul {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {a b c : ℕ} (M : Matrix (Fin a) (Fin b) (padicComplexPowerSeries p h))
    (M' : Matrix (Fin b) (Fin c) (padicComplexPowerSeries p h)) (hM : ∀ i j, M i j ∈ openDiscConvergentSubring p h) (hM' : ∀ i j, M' i j ∈ openDiscConvergentSubring p h) :
    (∀ i j, (M * M') i j ∈ openDiscConvergentSubring p h) ∧ (M * M').map (evA p ζ) = M.map (evA p ζ) * M'.map (evA p ζ) := by
  refine ⟨fun i j => by rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hM i l) (hM' l j), ?_⟩
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply,
    Bd.evA_sum hζ _ _ fun l => mul_mem (hM i l) (hM' l j)]
  exact Finset.sum_congr rfl fun l _ => Bd.evA_mul hζ (hM i l) (hM' l j)
theorem matrix_aeval_mem_and_map_eval_aeval {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {a : ℕ} (T : Matrix (Fin a) (Fin a) (padicComplexPowerSeries p h))
    (hT : ∀ i j, T i j ∈ openDiscConvergentSubring p h) (f : ℤ[X]) :
    (∀ i j, (aeval T f) i j ∈ openDiscConvergentSubring p h) ∧ (aeval T f).map (evA p ζ) = aeval (T.map (evA p ζ)) f := by
  let T' : Matrix (Fin a) (Fin a) (openDiscConvergentSubring p h) := fun a b => ⟨T a b, hT a b⟩
  have h1 : T = (openDiscConvergentSubring p h).subtype.mapMatrix T' := by ext a b; rfl
  have h2 : T.map (evA p ζ) = (openDiscEvalHom hζ).mapMatrix T' := by ext a b; rfl
  have e2 : aeval T f = (openDiscConvergentSubring p h).subtype.mapMatrix (aeval T' f) := by
    rw [mapMatrix_aeval_intPolynomial (openDiscConvergentSubring p h).subtype T' f, ← h1]
  rw [e2, h2, ← mapMatrix_aeval_intPolynomial (openDiscEvalHom hζ) T' f]
  exact ⟨fun i j => ((aeval T' f) i j).2, by ext a b; rfl⟩
theorem polyradiusGaussNorm_zA_le_one {h : ℕ} {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (f : padicIntMvPowerSeries p h) :
    polyradiusGaussNorm (fun _ : Fin h => r) (zA p f) ≤ 1 := by
  refine Real.iSup_le (fun I => ?_) zero_le_one
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun i _ => pow_nonneg h0.le _)
    (Finset.prod_le_one₀ (fun i _ => pow_nonneg h0.le _) fun i _ => pow_le_one₀ h0.le h1.le)
  rw [MvPowerSeries.coeff_map]
  show ‖algebraMap ℚ_[p] ℂ_[p] _‖ ≤ 1
  rw [norm_algebraMap']
  exact PadicInt.norm_le_one _
theorem dotProduct_aeval_mulVec_eq_eval_mul {K : Type} [Field K] {R : ℕ} [Algebra ℤ (Matrix (Fin R) (Fin R) K)]
    (T : Matrix (Fin R) (Fin R) K) (d x : Fin R → K) (k : ℤ)
    (hd : d ᵥ* T = 0) (hx : ∀ z, d ⬝ᵥ z = 0 → x ⬝ᵥ (T *ᵥ z) = k * (x ⬝ᵥ z)) (f : ℤ[X]) (z : Fin R → K)
    (hz : d ⬝ᵥ z = 0) : x ⬝ᵥ (aeval T f *ᵥ z) = ((f.eval k : ℤ) : K) * (x ⬝ᵥ z) := by
  have hp : ∀ n : ℕ, d ⬝ᵥ (T ^ n *ᵥ z) = 0 ∧ x ⬝ᵥ (T ^ n *ᵥ z) = (k : K) ^ n * (x ⬝ᵥ z) := fun n => by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hx _ ih.1, ih.2, Matrix.dotProduct_mulVec, hd]
      exact ⟨zero_dotProduct _, by ring⟩
  rw [aeval_eq_sum_range, eval_eq_sum_range, Matrix.sum_mulVec, dotProduct_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, Matrix.smul_mulVec, dotProduct_smul, (hp n).2, zsmul_eq_mul,
    mul_assoc]

variable (p)
theorem senOperatorPreservesCycles_holds : SenOperatorPreservesCycles p := Bd.bd_Rel p

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
