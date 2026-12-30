import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.DiagonalMove
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.ZeroCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.SmoothedForm
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Translates.Convolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.TranslateSumZeroCoefficient (step_act fourierCoeffChain_act_and_continuous co_act step0 co_lev ty0)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def ColumnZeroCoefficient (p : ℕ) (φ : G k n → ℂ) (g : G k n) : ℂ := avg fun x : Fin p → Ad k => co 1 p φ (RankinSelbergDefinitions.col p x * g)

lemma op_step (hp : St_psi) (p : ℕ) (φ : G k n → ℂ) : ColumnZeroCoefficient p φ = step (0 : k) p (co 1 p φ) := by
  funext g; exact (step0 hp p _ g).symm

lemma op_act (hp : St_psi) (ha : St_avg) (p : ℕ) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) :
    ColumnZeroCoefficient p (act μ φ) = act μ (ColumnZeroCoefficient p φ) := by
  rw [op_step hp, op_step hp, co_act hp ha 1 p μ hφ]
  exact step_act hp ha 0 p μ (fourierCoeffChain_act_and_continuous hp ha 1 μ hφ _).2

lemma columnZeroCoefficient_rightTranslate (h1 : St_co1) (p : ℕ) (φ : G k n → ℂ) (y g : G k n) : ColumnZeroCoefficient p (fun x => φ (x * y)) g = ColumnZeroCoefficient p φ (g * y) := by
  unfold ColumnZeroCoefficient
  congr 1; funext x
  rw [(h1 k n 1).rt p φ y, mul_assoc]

lemma op_lev (h1 : St_co1) (p : ℕ) {φ : G k n → ℂ} (M : (Ad k)ˣ) (hF : Lev Set.univ M φ) : Lev Set.univ M (ColumnZeroCoefficient p φ) := by
  intro y g hy
  unfold ColumnZeroCoefficient
  congr 1; funext x
  rw [← mul_assoc]; exact co_lev h1 1 p M hF y _ hy

lemma columnZeroCoefficient_mul_left (hp : St_psi) (hm : St_mat) (ha : St_avg) (hcoC : MirabolicCoefficientProperties) (p : ℕ) (hpn : p ≤ n) {φ : G k n → ℂ} (hφ : Continuous φ)
    (hI : IsInvariantRationalUnipotentFromRow n φ) (z g : G k n) (hz : IsUnipotentTrivialColumns₂ p z) (hs : sup p z = 0) : ColumnZeroCoefficient p φ (z * g) = ColumnZeroCoefficient p φ g := by
  obtain ⟨c1, c2, c3, -⟩ := hcoC k n 1 φ n hφ hI p hpn
  have := ty0 hm ha 1 p hpn (co 1 p φ) c1 c2 c3 z g hz
  unfold ColumnZeroCoefficient
  rw [this, hs, mul_zero, ← map_zero (algebraMap k (Ad k)), (hp k).2.2.2.1, one_mul]

lemma act_left {H : Type} [Group H] (μ : H →₀ ℂ) {F : H → ℂ} {L : H} (h : ∀ g, F (L * g) = F g) (g : H) :
    act μ F (L * g) = act μ F g := by
  unfold act
  exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, h]

lemma act_comp_transposeInverse {R : Type} [CommRing R] (μ : GL (Fin n) R →₀ ℂ) (F : GL (Fin n) R → ℂ) :
    act μ F ∘ transposeInverse₃ = act (μ.mapDomain transposeInverse₃) (F ∘ transposeInverse₃) := by
  funext g
  show act μ F (transposeInverse₃ g) = _
  unfold act
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ a b; ring)]
  exact Finsupp.sum_congr fun x _ => by
    show _ = _ * F (transposeInverse₃ (g * transposeInverse₃ x)); rw [transposeInv_mul₆, transposeInv_transposeInv₇]

end GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
