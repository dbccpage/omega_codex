import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslateSumZeroCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def)
open GeneralLinearForms.Proofs₂.FourierCoefficientContinuity (step_cont')
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_int cont_col)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem step_act [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) :
    step c p (act μ φ) = act μ (step c p φ) := by
  funext g
  rw [act_def]
  unfold step avg
  simp only [act_def, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc, mul_assoc]
  · intro y _
    refine (ha k (Fin p)).int _ ?_
    have := (cont_int hp c p φ hφ).comp (Continuous.prodMk (continuous_const (y := g * y)) continuous_id)
    have h2 := this.const_smul (μ y)
    refine h2.congr fun x => ?_
    rw [mul_assoc, mul_assoc]
    rfl

theorem fourierCoeffChain_act_and_continuous [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) (j : ℕ) :
    coF c (act μ φ) j = act μ (coF c φ j) ∧ Continuous (coF c φ j) := by
  induction j with
  | zero => exact ⟨rfl, hφ⟩
  | succ j ih =>
    refine ⟨?_, step_cont' hp ha c _ ih.2⟩
    show step c _ (coF c (act μ φ) j) = act μ (step c _ (coF c φ j))
    rw [ih.1, step_act hp ha c _ μ ih.2]

theorem co_act [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) :
    co c p (act μ φ) = act μ (co c p φ) := (fourierCoeffChain_act_and_continuous hp ha c μ hφ _).1

theorem step0 [AdeleTopologyProperties k] (hp : St_psi) (p : ℕ) (φ : G k n → ℂ) (g : G k n) :
    step (0 : k) p φ g = avg fun x : Fin p → Ad k => φ (RankinSelbergDefinitions.col p x * g) := by
  unfold step
  congr 1; funext x
  rw [map_zero, zero_mul, ← map_zero (algebraMap k (Ad k)), (hp k).2.2.2.1, map_one, mul_one]

theorem mirabolic_column {R : Type} [CommRing R] (M : MatApi R n) (p : ℕ) (hp : p ≤ n) (x : Fin p → R) :
    IsUnipotentFromRow p (RankinSelbergDefinitions.col p x : GL (Fin n) R) :=
  (M.qz p hp _).2 ⟨RankinSelbergDefinitions.col p x, 1, (M.col p x x).1, by simp⟩

theorem co_lev [AdeleTopologyProperties k] (h1 : St_co1) (c : k) (p : ℕ) {F : G k n → ℂ} (M : (Ad k)ˣ) (hF : Lev Set.univ M F) : Lev Set.univ M (co c p F) := by
  intro y g hy
  rw [← (h1 k n c).rt p F y g]
  congr 1; funext x; exact hF y x hy

theorem ty0 [AdeleTopologyProperties k] (hm : St_mat) (ha : St_avg) (c : k) (p : ℕ) (hpn : p ≤ n) (W : G k n → ℂ) (hW : Continuous W) (hI : IsInvariantRationalUnipotentFromRow p W)
    (hZ : ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → W (y * g) = psi (algebraMap k _ c * sup p y) * W g) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ p y) :
    avg (fun x : Fin p → Ad k => W (RankinSelbergDefinitions.col p x * (y * g))) =
      psi (algebraMap k _ c * sup p y) * avg fun x : Fin p → Ad k => W (RankinSelbergDefinitions.col p x * g) := by
  have M := hm (Ad k) n
  obtain ⟨u, y', hy', rfl⟩ := M.zc p y hy
  have key : ∀ x : Fin p → Ad k, W (RankinSelbergDefinitions.col p x * (y' * RankinSelbergDefinitions.col p u * g)) =
      psi (algebraMap k _ c * sup p y') * W (RankinSelbergDefinitions.col p (x + u) * g) := fun x => by
    have hq := (M.qs p).2.2 _ (mirabolic_column M p hpn x)
    obtain ⟨h1, h2⟩ := M.nor p (p + 1) (RankinSelbergDefinitions.col p x)⁻¹ y' (Nat.le_succ p) hq hy'
    rw [inv_inv] at h1 h2
    rw [← h2 (Nat.lt_succ_self p), ← hZ _ _ h1, (M.col p x u).2.1]
    congr 1; group
  have hs : sup p (y' * RankinSelbergDefinitions.col p u) = sup p y' := by
    rw [M.sup p y' _ hy'.1 (M.col p u u).1.1, (M.col p u u).2.2 p]; simp
  simp only [key, hs]
  have hF : Continuous fun x : Fin p → Ad k => W (RankinSelbergDefinitions.col p x * g) :=
    hW.comp ((cont_col p).mul continuous_const)
  have hP : Per fun x : Fin p → Ad k => W (RankinSelbergDefinitions.col p x * g) := fun ξ x => by
    show W (RankinSelbergDefinitions.col p (ra ξ + x) * g) = _
    have e : (RankinSelbergDefinitions.col p (ra ξ) : G k n) = rat (RankinSelbergDefinitions.col p ξ) := (((hm k n).map _ (algebraMap k (Ad k))).1 p ξ).symm
    rw [(M.col p _ x).2.1, e, mul_assoc]
    exact hI _ _ (mirabolic_column (hm k n) p hpn ξ)
  rw [← (ha k (Fin p)).shift _ u hF hP]
  exact integral_const_mul _ _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → MirabolicCoefficientProperties → ArchimedeanKernelConvolution → CutoffVectorZeroCoefficientsVanish := by
  intro _ _ _ hpsi havg hmat hco1 _ hcoC hcvE k _ _ _ m c S r ν _ κ M₀ μ M U C sh F _ hK hD hF p hp0 hpm g hg
  obtain ⟨s, x, hs, hq, hx, rfl⟩ := hg
  obtain ⟨K0, K1, H⟩ := hcvE k (m + 1) r ν κ (Nat.succ_pos m) hK
  obtain ⟨c1, -, -, c4, c5, -⟩ := H F C hF.cont hF.le
  obtain ⟨d1, d2, d3, -⟩ := hcoC k (m + 1) c (cvE ν κ F) (m + 1) c1 (c4 _ hF.inv) p (by omega)
  rw [← step0 hpsi, co_act hpsi havg c p μ c1, step_act hpsi havg 0 p μ d1]
  refine hD.zero _ s x p ?_ hs hq hx hp0 hpm ?_
  · intro y g hy
    rw [step0 hpsi, step0 hpsi]
    congr 1; funext z
    rw [← mul_assoc]
    exact co_lev hco1 c p M₀ (c5 M₀ hF.lev) y _ ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩
  · intro y g hy _
    rw [step0 hpsi, step0 hpsi]
    exact ty0 hmat havg c p (by omega) _ d1 d2 d3 y g hy

end GeneralLinearForms.Proofs₂.TranslateSumZeroCoefficient
