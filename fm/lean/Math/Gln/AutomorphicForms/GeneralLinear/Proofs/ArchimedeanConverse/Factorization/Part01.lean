import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.LocalSlice
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.GaugeLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.FactorizationKernelMean (realComponent_realEmbed ext_realComponent slice)
open GeneralLinearForms.Proofs₂.EisensteinSections (gg_id_comp_mul gaugeCondition_const_mul gaugeCondition_congr)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fac (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {W : G k n → ℂ} (h1 : W 1 ≠ 0)
    (hW : ∀ τ x y, gA A τ y = 1 → W (y * jA A τ x) * W 1 = W (jA A τ x) * W y) (T : Finset (k →+* ℂ)) :
    ∀ x : GL (Fin n) (EE k), (∀ i ∉ T, A.gI i x = 1) → ∀ y : G k n, glInfiniteComponent y = 1 → W (y * jE x) = W y * ∏ i ∈ T, (W (jA A i (A.gI i x)) / W 1) := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx y _
    have : x = 1 := ext_realComponent A fun i => by rw [hx i (by simp), map_one]
    simp [this]
  | insert τ T hτ ih =>
    intro x hx y hy
    have ex : x = (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹) * A.infinitePlaceEmbedding₃ τ (A.gI τ x) := by group
    have g1 : A.gI τ (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹) = 1 := by rw [map_mul, map_inv, realComponent_realEmbed]; simp
    have g2 : ∀ i, i ≠ τ → A.gI i (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹) = A.gI i x := fun i hi => by rw [map_mul, map_inv, realComponent_realEmbed]; simp [hi]
    have e1 : y * jE x = (y * jE (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹)) * jA A τ (A.gI τ x) := by
      conv_lhs => rw [ex]
      rw [map_mul, mul_assoc]; rfl
    have e2 : gA A τ (y * jE (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹)) = 1 := by
      show A.gI τ (glInfiniteComponent _) = 1
      rw [map_mul, hy, one_mul, ((hc k n).jE _).1, g1]
    have e3 := hW τ (A.gI τ x) _ e2
    have e4 := ih (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹) (fun i hi => by
      by_cases e : i = τ
      · rw [e, g1]
      · rw [g2 i e]; exact hx i (by simp [e, hi])) y hy
    have e5 : ∏ i ∈ T, (W (jA A i (A.gI i (x * (A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹))) / W 1) = ∏ i ∈ T, (W (jA A i (A.gI i x)) / W 1) :=
      Finset.prod_congr rfl fun i hi => by rw [g2 i (fun e => hτ (e ▸ hi))]
    rw [Finset.prod_insert hτ, e1, eq_div_of_mul_eq h1 e3, e4, e5]; ring

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → StabilityUnderRealConvolution → GodementJacquetEquationOfWhittaker → WhittakerProductOverRealPlaces := by
  intro _ K hC hJ hW k _ _ _ _ A n S M a β ω r Θ hq h1 hf
  obtain ⟨r', H⟩ := hJ k A n r
  obtain ⟨_, H2, _⟩ := H S M a β ω Θ hq
  obtain ⟨C, hCb⟩ := H2 1
  refine ⟨r', co 1 0 Θ, fun τ x => co 1 0 Θ (jA A τ x) / co 1 0 Θ 1, ⟨⟨1, map_one _, h1⟩, fun y x hy => ?_⟩, h1, fun τ => ⟨?_, ?_⟩⟩
  · rw [Int.cast_one]; exact fac K.cmp A h1 hf Finset.univ x (fun i hi => absurd (Finset.mem_univ i) hi) y hy
  · obtain ⟨s1, s2, ω', s3⟩ := slice K hC K.co1 A τ hq.1.1 hq.2.1 hq.2.2.1 (g := 1) (map_one _)
    simp only [one_mul] at s1 s2 s3
    refine ⟨s1.div_const _, fun y g hy => by beta_reduce; rw [s2 y g hy, mul_div_assoc], ⟨C / ‖co 1 0 Θ 1‖, fun x => ?_⟩, ⟨ω', fun z g => by beta_reduce; rw [s3, mul_div_assoc]⟩, ?_⟩
    · have := hCb τ x
      rw [one_mul] at this
      beta_reduce
      rw [norm_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right this (norm_nonneg _)
    · exact gaugeCondition_congr volume _ _ (gaugeCondition_const_mul volume _ _ _ (gg_id_comp_mul volume (jA A τ) (β τ) _ ((hW k A n r τ (β τ) Θ hq.1 (hq.2.2.2.2.1 τ)).1) 1) (co 1 0 Θ 1)⁻¹)
        (fun g => by beta_reduce; rw [one_mul, div_eq_inv_mul])
  · simp only [map_one]; exact div_ne_zero h1 h1

end GeneralLinearForms.Proofs₂.FactorizationFirstPart
