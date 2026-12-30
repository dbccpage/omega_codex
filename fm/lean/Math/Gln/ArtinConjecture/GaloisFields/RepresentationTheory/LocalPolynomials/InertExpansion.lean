import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.InertMean
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitMeanSquare
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def dominantWeightSize {n : ℕ} (μ : UnitaryLift.Dom n) : ℤ := ∑ i, μ.1 i

def dominantWeightsUpTo (n : ℕ) (L : ℤ) : Finset (UnitaryLift.Dom n) := (finite_dominantWeights_sum_le n L).toFinset

theorem mem_dominantWeightsUpTo {n : ℕ} {L : ℤ} {μ : UnitaryLift.Dom n} : μ ∈ dominantWeightsUpTo n L ↔ dominantWeightSize μ ≤ L := by
  unfold dominantWeightsUpTo dominantWeightSize; simp

theorem torusIntegralSp_eq_zero_of_lt {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (μ : UnitaryLift.Dom n)
    (hp : ((e + S.card : ℕ) : ℤ) < dominantWeightSize μ) : TorusIntegralSp n sp f S μ = 0 := by
  have h1 := locPoly_restrict_mem_symplecticTorusPolynomials hsp ζ e f hf
  have h2 := mul_mem_symplecticTorusPolynomials h1 (subsetMonomialSp_mem_symplecticTorusPolynomials S)
  have h3 := integral_mul_symplecticCharacter_eq_zero_of_degree_lt h2 μ hp
  unfold TorusIntegralSp
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Pi.mul_apply]

theorem inertExpansion_eq_finite_sum {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (y x : Fin n → ℂ) :
    FSp n sp y x f = (((2 ^ n * n.factorial : ℕ)) : ℂ)⁻¹ * RootFactorSp y x *
      ∑ μ ∈ dominantWeightsUpTo n (e + Fintype.card ((Fin n ⊕ Fin n) × Fin n) : ℕ),
        SymplecticTransfer.schur μ.1 y * ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * TorusIntegralSp n sp f S μ := by
  unfold FSp
  congr 1
  refine tsum_eq_sum fun μ hμ => ?_
  rw [mem_dominantWeightsUpTo, not_le] at hμ
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => ?_)
  rw [torusIntegralSp_eq_zero_of_lt hsp ζ e f hf S μ (lt_of_le_of_lt ?_ hμ), mul_zero]
  have a1 := Finset.card_le_univ S
  push_cast; omega

theorem differentiableAt_inertExpansion {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y x : E → Fin n → ℂ) (h0 : Differentiable ℂ y) (g0 : Differentiable ℂ x) (z₀ : E)
    (hden : (∏ i, ∏ j ∈ Ioi i, (1 - x z₀ i * x z₀ j)) * (∏ i, ∏ j, (1 - y z₀ i * x z₀ j)) ≠ 0) :
    DifferentiableAt ℂ (fun z => FSp n sp (y z) (x z) f) z₀ := by
  simp only [inertExpansion_eq_finite_sum hsp ζ e f hf]
  have hD : DifferentiableAt ℂ (fun z => RootFactorSp (y z) (x z)) z₀ := by
    unfold RootFactorSp
    set Nf : E → ℂ := fun z => ∏ i, ∏ j, (1 - x z i * x z j) with hNf
    set Df : E → ℂ := fun z => (∏ i, ∏ j ∈ Ioi i, (1 - x z i * x z j)) * ∏ i, ∏ j, (1 - y z i * x z j) with hDf
    have hN : Differentiable ℂ Nf := differentiable_prod_prod_one_sub_mul x x g0 g0
    have hDd : Differentiable ℂ Df := (diff_prod _ _ fun i _ => diff_prod _ _ fun j _ =>
      (differentiable_const _).sub (((differentiable_pi.1 g0) i).mul ((differentiable_pi.1 g0) j))).mul
        (differentiable_prod_prod_one_sub_mul y x h0 g0)
    have hD0 : Df z₀ ≠ 0 := hden
    simp only [div_eq_mul_inv]
    exact (hN z₀).mul ((hDd z₀).inv hD0)
  refine ((differentiableAt_const _).mul hD).mul ?_
  refine (diff_sum _ _ fun μ _ => ?_) z₀
  refine ((schur_diff μ).comp h0).mul (diff_sum _ _ fun S _ => ?_)
  refine Differentiable.mul ?_ (differentiable_const _)
  unfold cfC
  exact diff_prod _ _ fun k _ => ((differentiable_pi.1 g0) k.2).neg

theorem inertExpansion_eq_sum_subsets {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (y x : Fin n → ℂ) :
    FSp n sp y x f = (((2 ^ n * n.factorial : ℕ)) : ℂ)⁻¹ * RootFactorSp y x *
      ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * ∑ μ ∈ dominantWeightsUpTo n (e + S.card : ℕ),
        SymplecticTransfer.schur μ.1 y * TorusIntegralSp n sp f S μ := by
  rw [inertExpansion_eq_finite_sum hsp ζ e f hf]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsub : dominantWeightsUpTo n (e + S.card : ℕ) ⊆ dominantWeightsUpTo n (e + Fintype.card ((Fin n ⊕ Fin n) × Fin n) : ℕ) := by
    intro μ hμ
    rw [mem_dominantWeightsUpTo] at hμ ⊢
    refine hμ.trans ?_
    have a1 := Finset.card_le_univ S
    push_cast; omega
  rw [← Finset.sum_subset hsub fun μ hμ hμ' => ?_]
  · exact Finset.sum_congr rfl fun μ _ => by ring
  · rw [mem_dominantWeightsUpTo, not_le] at hμ'
    rw [torusIntegralSp_eq_zero_of_lt hsp ζ e f hf S μ (by exact_mod_cast hμ')]; ring

theorem norm_numeratorCoeffSp_le_pow_card {n : ℕ} (Xb : ℝ) (hXb : 0 ≤ Xb) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ Xb)
    (S : Finset ((Fin n ⊕ Fin n) × Fin n)) : ‖cfC x S‖ ≤ Xb ^ S.card := by
  unfold cfC
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by rw [norm_neg]; exact hx _

def weylWeightSp (n : ℕ) (θ : Fin n → ℝ) : ℝ := ‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2

theorem continuous_weylWeightSp (n : ℕ) : Continuous (weylWeightSp n) := (continuous_norm.comp (continuous_alternantC_zero n)).pow 2

theorem sum_torusIntegralSp_eq_integral {n : ℕ} {sp : Prop} (f : grp n sp → ℂ) (hf : f ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) (hsp : ¬ sp)
    (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (B : Finset (UnitaryLift.Dom n)) (a : UnitaryLift.Dom n → ℂ) :
    ∑ μ ∈ B, a μ * TorusIntegralSp n sp f S μ =
      ∫ θ, f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) *
        conj (∑ μ ∈ B, conj (a μ) * conj (mC S θ * UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)))) * (weylWeightSp n θ : ℂ) ∂nu n := by
  obtain ⟨hfc, Cf, hCf⟩ := continuous_bounded_of_mem_tracePolynomials f hf
  have hint : ∀ μ : UnitaryLift.Dom n, Integrable (fun θ => (f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) * mC S θ) *
      (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ)) (nu n) := fun μ =>
    integ_kSp μ _ ((hfc.comp (continuous_mk_diagonal_symplecticTorus hsp)).mul (continuous_subsetMonomialSp S)) Cf fun θ => by
      rw [norm_mul, norm_subsetMonomialSp, mul_one]; exact hCf _
  unfold TorusIntegralSp
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun μ _ => (hint μ).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ => by unfold wSp weylWeightSp; ring

def dominantWeightHalfPowSum (n : ℕ) : ℝ := ∑' μ : UnitaryLift.Dom n, (1 / 2 : ℝ) ^ dominantWeightSize μ

theorem dominantWeightHalfPowSum_nonneg (n : ℕ) : 0 ≤ dominantWeightHalfPowSum n := tsum_nonneg fun p => zpow_nonneg (by norm_num) _

theorem sum_le_mul_dominantWeightHalfPowSum {n : ℕ} (B : Finset (UnitaryLift.Dom n)) (L : ℤ) (hB : ∀ p ∈ B, dominantWeightSize p ≤ L)
    (g : UnitaryLift.Dom n → ℝ) (K A : ℝ) (hK : 0 ≤ K) (hA : 1 ≤ A) (hg : ∀ p ∈ B, g p ≤ K * A ^ dominantWeightSize p) :
    ∑ p ∈ B, g p ≤ K * dominantWeightHalfPowSum n * (2 * A) ^ L := by
  have hs : Summable fun p : UnitaryLift.Dom n => (1 / 2 : ℝ) ^ dominantWeightSize p := summable_half_pow_sum n
  have h2A : 1 ≤ 2 * A := by linarith
  calc ∑ p ∈ B, g p ≤ ∑ p ∈ B, K * (2 * A) ^ L * (1 / 2 : ℝ) ^ dominantWeightSize p := Finset.sum_le_sum fun p hp => by
        refine (hg p hp).trans ?_
        have e : A ^ dominantWeightSize p = (2 * A) ^ dominantWeightSize p * (1 / 2 : ℝ) ^ dominantWeightSize p := by
          rw [← mul_zpow]; congr 1; ring
        rw [e, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (zpow_nonneg (by norm_num) _)
        exact zpow_le_zpow_right₀ h2A (hB p hp)
    _ = K * (2 * A) ^ L * ∑ p ∈ B, (1 / 2 : ℝ) ^ dominantWeightSize p := by rw [Finset.mul_sum]
    _ ≤ K * (2 * A) ^ L * dominantWeightHalfPowSum n := by
        refine mul_le_mul_of_nonneg_left (hs.sum_le_tsum B fun p _ => zpow_nonneg (by norm_num) _) ?_
        exact mul_nonneg hK (zpow_nonneg (by linarith) _)
    _ = K * dominantWeightHalfPowSum n * (2 * A) ^ L := by ring

theorem norm_symplecticCharacter_le_two_zpow (n : ℕ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (μ : UnitaryLift.Dom n) (θ : Fin n → ℝ),
    ‖UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ))‖ ≤ C₁ * (2 : ℝ) ^ dominantWeightSize μ := by
  obtain ⟨C₁, C₁0, hC₁⟩ := symplecticCharacter_bd n (by norm_num : (1 : ℝ) < 2)
  refine ⟨C₁, C₁0, fun μ θ => (hC₁ μ _ fun a => (norm_symplecticEigenvalues θ a).le).trans ?_⟩
  rw [prod_zpow_eq_zpow_sum_real _ _ (by norm_num)]; rfl

theorem norm_sum_schur_spchar_le {n : ℕ} (C₀ : ℝ) (C₀0 : 0 ≤ C₀) (hC₀ : ∀ (μ : UnitaryLift.Dom n) (Y : ℝ), 0 < Y → ∀ y : Fin n → ℂ,
    (∀ i, ‖y i‖ ≤ Y) → ‖SymplecticTransfer.schur μ.1 y‖ ≤ C₀ * (2 * Y) ^ (∑ i, μ.1 i))
    (C₁ : ℝ) (C₁0 : 0 ≤ C₁) (hC₁ : ∀ (μ : UnitaryLift.Dom n) (θ : Fin n → ℝ),
      ‖UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ))‖ ≤ C₁ * (2 : ℝ) ^ dominantWeightSize μ)
    (Yb : ℝ) (hYb : 1 ≤ Yb) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ Yb)
    (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (B : Finset (UnitaryLift.Dom n)) (L : ℤ) (hB : ∀ p ∈ B, dominantWeightSize p ≤ L)
    (θ : Fin n → ℝ) :
    ‖∑ μ ∈ B, conj (SymplecticTransfer.schur μ.1 u) * conj (mC S θ * UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)))‖ ≤
      C₀ * C₁ * dominantWeightHalfPowSum n * (2 * (2 * Yb * 2)) ^ L := by
  refine (norm_sum_le _ _).trans (sum_le_mul_dominantWeightHalfPowSum B L hB _ _ _ (by positivity) (by linarith) fun μ _ => ?_)
  rw [norm_mul, Complex.norm_conj, Complex.norm_conj, norm_mul, norm_subsetMonomialSp, one_mul]
  have a1 := hC₀ μ Yb (by linarith) u hu
  have a3 := hC₁ μ θ
  calc ‖SymplecticTransfer.schur μ.1 u‖ * ‖UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ))‖ ≤ (C₀ * (2 * Yb) ^ (∑ i, μ.1 i)) *
        (C₁ * (2 : ℝ) ^ dominantWeightSize μ) :=
        mul_le_mul a1 a3 (norm_nonneg _) (mul_nonneg C₀0 (zpow_nonneg (by linarith) _))
    _ = C₀ * C₁ * (2 * Yb * 2) ^ dominantWeightSize μ := by
        rw [show dominantWeightSize μ = ∑ i, μ.1 i from rfl, mul_zpow (2 * Yb) (2 : ℝ)]; ring

end ArtinGaloisProofs.a12_l7n_triv7
