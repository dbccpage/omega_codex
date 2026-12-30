import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.KernelMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.FactorizationKernelMean
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem stepP (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hker : RealPlaceWhittakerKernels) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M a β ω r r'} {Θ : G k (m + 1) → ℂ} (J : InductionStepProperty A (m + 1) r r')
    (hq : GlobalWhittakerConditions A S M a β ω r Θ) (h1 : co 1 0 Θ 1 ≠ 0) (τ : k →+* ℂ) :
    ∃ (κ : GL (Fin (m + 1)) ℝ → ℂ) (a' : GL (Fin m) ℝ → ℂ), GlobalWhittakerConditions A S M a β ω r (cJ A τ κ Θ) ∧ co 1 0 (cJ A τ κ Θ) 1 ≠ 0 ∧
      (∀ h g, gA A τ g = 1 → co 1 0 (cJ A τ κ Θ) (jA A τ (up m.le_succ h) * g) = a' h * co 1 0 (cJ A τ κ Θ) g) ∧
      ∀ g, co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ x := by
  have Jq := J S M a β ω Θ hq
  have g1 : gA A τ (1 : G k (m + 1)) = 1 := map_one _
  obtain ⟨s1, -, -⟩ := slice K hC K.co1 A τ hq.1.1 hq.2.1 hq.2.2.1 g1
  have f1 : co 1 0 Θ (1 * jA A τ 1) = co 1 0 Θ 1 := by rw [map_one, mul_one]
  have hη : 0 < ‖co 1 0 Θ 1‖ / 2 := by have := norm_pos_iff.2 h1; linarith
  obtain ⟨δ, hδ, hn⟩ := exists_norm_sub_le_near_one s1 hη
  obtain ⟨b, κ, a', -, b0, bs, bi, b1, κm, κi, hcta, H⟩ := hker m 1 r' δ (Or.inl rfl) hδ
  have ha : a' 1 = 1 := by
    have := hcta.2.1
    rwa [if_pos rfl] at this
  have Jk := Jq.2.2 τ κ κm κi
  have hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a' h * GeneralLinearIntegral volume fun x => W x * b x :=
    fun W C ω c1 c2 c3 c4 => (H W C ω c1 c2 c3 c4).1
  have E : ∀ {g : G k (m + 1)}, gA A τ g = 1 → ∀ h, co 1 0 (cJ A τ κ Θ) (jA A τ (up m.le_succ h) * g) = a' h * GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t) * b t :=
    fun hg h => coeff_placeConvolution_eq_integral K hC K.co1 A τ hq.1.1 hq.2.1 hq.2.2.1 Jq.2.1 Jk.2.1 hk hg h
  have E1 : ∀ {g : G k (m + 1)}, gA A τ g = 1 → co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t) * b t := fun {g} hg => by
    have := E hg 1
    rwa [map_one, map_one, one_mul, ha, one_mul] at this
  refine ⟨κ, a', Jk.1, ?_, fun h g hg => by rw [E hg, E1 hg], Jk.2.1⟩
  rw [E1 g1]
  intro h0
  have := mean s1 hη.le hn b0 bs bi b1
  rw [h0, zero_sub, norm_neg, f1] at this
  linarith

end

end GeneralLinearForms.Proofs₂.FactorizationThirdPart
