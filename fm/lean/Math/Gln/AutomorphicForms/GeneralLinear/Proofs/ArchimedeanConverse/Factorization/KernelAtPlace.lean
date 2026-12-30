import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.MeansNearIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.EisensteinLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq upperBlock_archEmbedding)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem lim1 {u : ℕ → ℂ} {L : ℂ} (h : ∀ n : ℕ, ‖u n - L‖ ≤ 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 L) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h tendsto_one_div_add_atTop_nhds_zero_nat)

theorem lim4 {L1 L2 L3 L4 : ℂ} (h : ∀ η : ℝ, 0 < η → ∃ I1 I2 I3 I4 : ℂ, ‖I1 - L1‖ ≤ η ∧ ‖I2 - L2‖ ≤ η ∧ ‖I3 - L3‖ ≤ η ∧ ‖I4 - L4‖ ≤ η ∧ I1 * I2 = I3 * I4) :
    L1 * L2 = L3 * L4 := by
  choose I1 I2 I3 I4 h1 h2 h3 h4 e using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have a := (lim1 h1).mul (lim1 h2)
  have b := (lim1 h3).mul (lim1 h4)
  rw [show (fun n => I1 n * I2 n) = fun n => I3 n * I4 n from funext e] at a
  exact tendsto_nhds_unique a b

theorem gA_uh_jE_eq_up_gI (hc : St_cmp) (hm : St_mat) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (j : k →+* ℂ) (x : GL (Fin m) (EE k)) : gA A j (uh (jE x : G k m)) = up m.le_succ (A.gI j x) := by
  show A.gI j (glInfiniteComponent (up m.le_succ (jE x : G k m))) = _
  rw [archComponent_upperBlock_eq hm, ((hc k m).jE x).1]
  exact ((hm (EE k) (m + 1)).map _ _).2.1 m m.le_succ _

theorem apply_eq_prod_places_mul (hc : St_cmp) (hm : St_mat) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (V : G k (m + 1) → ℂ) (ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ)
    (hE : ∀ i h g, gA A i g = 1 → V (jA A i (up m.le_succ h) * g) = ai i h * V g) (T : Finset (k →+* ℂ)) :
    ∀ x : GL (Fin m) (EE k), (∀ i ∉ T, A.gI i x = 1) → V (uh (jE x)) = (∏ i ∈ T, ai i (A.gI i x)) * V 1 := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx
    have : x = 1 := ext_realComponent A fun i => by rw [hx i (by simp), map_one]
    rw [this]; simp
  | insert j T hj ih =>
    intro x hx
    obtain ⟨x', e, h1, h2⟩ := peel A j x
    have e' : uh (jE x : G k m) = jA A j (up m.le_succ (A.gI j x)) * uh (jE x') := by
      conv_lhs => rw [e]
      rw [map_mul, map_mul, ← uh_jA_eq_jA_up hc hm]; rfl
    rw [e', hE _ _ _ (by rw [gA_uh_jE_eq_up_gI hc hm, h1, map_one]), ih x' fun i hi => ?_, Finset.prod_insert hj, mul_assoc]
    · congr 2
      exact Finset.prod_congr rfl fun i hi => by rw [h2 i fun e => hj (e ▸ hi)]
    · by_cases h : i = j
      · rw [h, h1]
      · rw [h2 i h]; exact hx i (by simp [h, hi])

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem co_sub2 (K : AdelicBasicFacts) (p : ℕ) (c1 c2 : ℂ) {φ ψ : G k n → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (g : G k n) :
    co 1 p (fun h => c1 * φ h - c2 * ψ h) g = c1 * co 1 p φ g - c2 * co 1 p ψ g := by
  have := GeneralLinearForms.Proofs₂.InductionStepUnfolding.co_sum K.psi K.avg (1 : k) p (Finset.univ : Finset Bool) (fun b => if b then c1 else -c2) (fun b => if b then φ else ψ)
    (fun b => by cases b <;> simpa)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  have e : (fun h => c1 * φ h - c2 * ψ h) = fun h => c1 * φ h + -c2 * ψ h := funext fun h => by ring
  rw [e, this]; ring

theorem coeff_placeConvolution_eq_integral (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {ω : (Ad k)ˣ → ℂ} {Θ : G k (m + 1) → ℂ} {r' : ℕ} (hc : Continuous Θ)
    (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ) (hz : ∀ z g, Θ (blockScalarDiagonal (m + 1) z * g) = ω z * Θ g) (hb : ∀ g : G k (m + 1), ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r')
    {κ : GL (Fin (m + 1)) ℝ → ℂ} {b : GL (Fin (m + 1)) ℝ → ℝ} {a : GL (Fin m) ℝ → ℂ}
    (hco : ∀ g, co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ x)
    (hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a h * GeneralLinearIntegral volume fun x => W x * b x)
    {g : G k (m + 1)} (hg : gA A τ g = 1) (h : GL (Fin m) ℝ) :
    co 1 0 (cJ A τ κ Θ) (jA A τ (up m.le_succ h) * g) = a h * GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t) * b t := by
  obtain ⟨s1, s2, ω', s3⟩ := slice K hC h1 A τ hc hi hz hg
  obtain ⟨C, hC'⟩ := hb g
  rw [← hk _ C ω' s1 s2 (hC' τ) s3 h, hco]
  unfold cvR
  congr 1
  funext x
  rw [← comm_at K.cmp A hg, mul_assoc, ← map_mul]

end

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
