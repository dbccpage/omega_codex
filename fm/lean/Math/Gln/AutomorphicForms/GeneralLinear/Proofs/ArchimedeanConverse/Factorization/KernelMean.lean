import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.InductionStep
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.ArchimedeanConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem kv (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M a β ω r r'} {Θ : G k (m + 1) → ℂ} (J : InductionStepProperty A (m + 1) r r') (hq : GlobalWhittakerConditions A S M a β ω r Θ)
    {κ : GL (Fin (m + 1)) ℝ → ℂ} {b : GL (Fin (m + 1)) ℝ → ℝ} {a' : GL (Fin m) ℝ → ℂ} (κm : Measurable κ) (κi : IGc volume (fun x => κ x * (bn x ^ r' : ℝ))) (ha : a' 1 = 1)
    (hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a' h * GeneralLinearIntegral volume fun x => W x * b x)
    (τ : k →+* ℂ) (x : GL (Fin (m + 1)) ℝ) {g : G k (m + 1)} (hg : gA A τ g = 1) :
    co 1 0 (cJ A τ κ fun g => Θ (g * jA A τ x)) g = GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t * jA A τ x) * b t := by
  have hx := (J S M a β ω Θ hq).1 τ x
  have Jx := J S M a β ω _ hx
  have := coeff_placeConvolution_eq_integral K hC h1 A τ hx.1.1 hx.2.1 hx.2.2.1 Jx.2.1 (Jx.2.2 τ κ κm κi).2.1 hk hg 1
  rw [map_one, map_one, one_mul, ha, one_mul] at this
  rw [this]
  congr 1
  funext t
  rw [(h1 k (m + 1) 1).rt]

theorem kv1 (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M a β ω r r'} {Θ : G k (m + 1) → ℂ} (J : InductionStepProperty A (m + 1) r r') (hq : GlobalWhittakerConditions A S M a β ω r Θ)
    {κ : GL (Fin (m + 1)) ℝ → ℂ} {b : GL (Fin (m + 1)) ℝ → ℝ} {a' : GL (Fin m) ℝ → ℂ} (κm : Measurable κ) (κi : IGc volume (fun x => κ x * (bn x ^ r' : ℝ))) (ha : a' 1 = 1)
    (hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a' h * GeneralLinearIntegral volume fun x => W x * b x)
    (τ : k →+* ℂ) {g : G k (m + 1)} (hg : gA A τ g = 1) :
    co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t * jA A τ 1) * b t := by
  have := kv K hC h1 J hq κm κi ha hk τ 1 hg
  simpa only [map_one, mul_one] using this

end

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.St_sh → EisensteinSums.WhittakerFactorisationAtPlace → EigenvectorFromZeros.St_uniq → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → RealPlaceWhittakerKernels → StabilityUnderRealConvolution → GodementJacquetEquationOfWhittaker → RamifiedCutoffCombinationExists → WhittakerFactorsAtOneRealPlace := by
  intro _ K h1 _ _ hC hsh _ hUq _ hker hJ hW hcutS k _ _ _ _ A m S M a β ω r Θ₁ ai _ hS hU h0 hM hC1 hne hE
  obtain ⟨r', J'⟩ := hJ k A (m + 1) r
  have J : InductionStepProperty A (m + 1) r r' := J'
  obtain ⟨μ, M', aS, hM', hμ, haS, hcut⟩ := hcutS k m S M hS hM
  obtain ⟨Sh, -, -, -, hSh⟩ := hsh k (m + 1) 1 S a (fun _ => 0) hU (fun u hu => ⟨by simpa using (hC1.2.2.2.1 u hu).1, h0 u hu, by simp⟩)
  have hSh' : ∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → (∀ u ∉ S, Sat u Φ (a u)) → ∀ y x, (∀ u ∉ S, gv u y = 1) → EisensteinSums.IsTrivialAtInfinityAndOn S x →
      co 1 0 Φ (y * x) = co 1 0 Φ y * Sh 0 x := fun Φ c i s => hSh 0 Φ c i fun u hu => by
    have : EisensteinSums.aZ a (fun _ => 0) 0 u = a u := by simp [EisensteinSums.aZ]
    rw [this]; exact s u hu
  have hcut1 := hcut Θ₁ hC1.1.1 hC1.2.1 hC1.2.2.2.2.2
  have hCΘ : GlobalWhittakerConditions A S M' a β ω r (act μ Θ₁) := cq_act_of_lev K hW hμ hC1 hcut1.1
  have w1 : co 1 0 (act μ Θ₁) 1 = aS 1 * co 1 0 Θ₁ 1 := by
    have := hcut1.2.2 1 1 ⟨map_one _, fun v _ => map_one _⟩ (fun u _ => map_one _)
    simpa using this
  have c1 : Continuous (co 1 0 Θ₁) := (hC k (m + 1) 1 Θ₁ (m + 1) hC1.1.1 hC1.2.1 0 (Nat.zero_le _)).1
  have c2 : Continuous (co 1 0 (act μ Θ₁)) := (hC k (m + 1) 1 _ (m + 1) hCΘ.1.1 hCΘ.2.1 0 (Nat.zero_le _)).1
  have cf : ∀ {F : G k (m + 1) → ℂ}, Continuous F → ∀ (τ : k →+* ℂ) (g : G k (m + 1)) (x : GL (Fin (m + 1)) ℝ), Continuous fun t => F (g * jA A τ t * jA A τ x) :=
    fun hF τ g x => hF.comp ((continuous_const.mul (continuous_place_embedding A τ)).mul continuous_const)
  have star : ∀ τ x y, gA A τ y = 1 → co 1 0 Θ₁ 1 * co 1 0 (act μ Θ₁) (y * jA A τ x) = co 1 0 Θ₁ (jA A τ x) * co 1 0 (act μ Θ₁) y := by
    intro τ x y hy
    refine lim4 fun η hη => ?_
    obtain ⟨d1, p1, n1⟩ := exists_norm_sub_le_near_one (cf c1 τ 1 1) hη
    obtain ⟨d2, p2, n2⟩ := exists_norm_sub_le_near_one (cf c2 τ y x) hη
    obtain ⟨d3, p3, n3⟩ := exists_norm_sub_le_near_one (cf c1 τ 1 x) hη
    obtain ⟨d4, p4, n4⟩ := exists_norm_sub_le_near_one (cf c2 τ y 1) hη
    set δ := min (min d1 d2) (min d3 d4) with hδ
    have pδ : 0 < δ := lt_min (lt_min p1 p2) (lt_min p3 p4)
    obtain ⟨b, κ, a', -, bp, bs, bi, b1, κm, κi, hct, hk'⟩ := hker m 1 r' δ (Or.inl rfl) pδ
    have ha : a' 1 = 1 := by
      rw [if_pos rfl] at hct; exact hct.2.1
    have hk := fun W C ω q1 q2 q3 q4 => (hk' W C ω q1 q2 q3 q4).1
    have st := step K hC h1 hUq J hM' hC1 hE hμ hcut hSh' κm κi ha hk τ x y
    have g1 : gA A τ (1 : G k (m + 1)) = 1 := map_one _
    rw [kv1 K hC h1 J hC1 κm κi ha hk τ g1, kv K hC h1 J hCΘ κm κi ha hk τ x hy, kv K hC h1 J hC1 κm κi ha hk τ x g1, kv1 K hC h1 J hCΘ κm κi ha hk τ hy] at st
    have mono : ∀ {d : ℝ}, δ ≤ d → ∀ z : GL (Fin (m + 1)) ℝ, b z ≠ 0 → ∀ i j, ‖(z.val - 1) i j‖ ≤ d := fun hd z hz i j => (bs z hz i j).trans hd
    have m1 := mean (cf c1 τ 1 1) hη.le n1 bp (mono ((min_le_left _ _).trans (min_le_left _ _))) bi b1
    have m2 := mean (cf c2 τ y x) hη.le n2 bp (mono ((min_le_left _ _).trans (min_le_right _ _))) bi b1
    have m3 := mean (cf c1 τ 1 x) hη.le n3 bp (mono ((min_le_right _ _).trans (min_le_left _ _))) bi b1
    have m4 := mean (cf c2 τ y 1) hη.le n4 bp (mono ((min_le_right _ _).trans (min_le_right _ _))) bi b1
    simp only [map_one, mul_one, one_mul] at m1 m2 m3 m4 st
    exact ⟨_, _, _, _, m1, m2, m3, m4, st⟩
  refine ⟨M', act μ Θ₁, hM', hCΘ, by rw [w1]; exact mul_ne_zero haS hne, fun τ x y hy => ?_⟩
  have s1 := star τ x y hy
  have s2 := star τ x 1 (map_one _)
  rw [one_mul] at s2
  refine mul_left_cancel₀ hne ?_
  linear_combination (co 1 0 (act μ Θ₁) 1) * s1 - (co 1 0 (act μ Θ₁) y) * s2

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
