import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitHolomorphy
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def weylWeightSU (n : ℕ) (θ : Fin (2 * n) → ℝ) : ℝ := ‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2

theorem wSU_eq_weylWeightSU (n : ℕ) (θ : Fin (2 * n) → ℝ) : wSU n θ = (weylWeightSU n θ : ℂ) := rfl

theorem continuous_weylWeightSU (n : ℕ) : Continuous (weylWeightSU n) := by
  have : Continuous fun θ : Fin (2 * n) → ℝ => weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) := by
    simp only [alternantA_eq_alt_add_rho]
    exact continuous_iff_continuousAt.2 fun θ => (alt_contAt _ (snocInvProd_torusExp_ne_zero θ)).comp
      (f := fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt
  exact (continuous_norm.comp this).pow 2

theorem T_int {n : ℕ} {sp : Prop} (f : grp n sp → ℂ) (hf : f ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) (hsp : sp)
    (S S' : Finset (Fin (2 * n + 1) × Fin n)) (B : Finset (UnitaryLift.Dom n × UnitaryLift.Dom n)) (a : UnitaryLift.Dom n × UnitaryLift.Dom n → ℂ) :
    ∑ p ∈ B, a p * TorusIntegralSU n sp f S S' p =
      ∫ θ, f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) *
        conj (∑ p ∈ B, conj (a p) * conj (mS S θ * mS' S' θ * SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) *
          (weylWeightSU n θ : ℂ) ∂nu (2 * n) := by
  obtain ⟨hfc, Cf, hCf⟩ := continuous_bounded_of_mem_tracePolynomials f hf
  have hint : ∀ p : UnitaryLift.Dom n × UnitaryLift.Dom n, Integrable (fun θ => (f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) *
      (mS S θ * mS' S' θ)) * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ)) (nu (2 * n)) := fun p =>
    integrable_mul_schur_mul_weightSU p _ ((hfc.comp (continuous_mk_diagonal_snocInvProd hsp)).mul ((continuous_subsetMonomialSU S).mul (cont_mS' S'))) Cf fun θ => by
      rw [norm_mul, norm_mul, norm_subsetMonomialSU, norm_mS', mul_one, mul_one]; exact hCf _
  unfold TorusIntegralSU
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => (hint p).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul, wSU_eq_weylWeightSU]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem pairSize_nonneg {n : ℕ} (p : UnitaryLift.Dom n × UnitaryLift.Dom n) : 0 ≤ dominantPairSize p :=
  add_nonneg (Finset.sum_nonneg fun i _ => WhittakerFunctionals.Dom.nonneg p.1 i) (Finset.sum_nonneg fun i _ => WhittakerFunctionals.Dom.nonneg p.2 i)

def sig (n : ℕ) : ℝ := ∑' p : UnitaryLift.Dom n × UnitaryLift.Dom n, (1 / 2 : ℝ) ^ dominantPairSize p

theorem sig_nonneg (n : ℕ) : 0 ≤ sig n := tsum_nonneg fun p => zpow_nonneg (by norm_num) _

theorem box_sum_bd {n : ℕ} (B : Finset (UnitaryLift.Dom n × UnitaryLift.Dom n)) (L : ℤ) (hB : ∀ p ∈ B, dominantPairSize p ≤ L)
    (g : UnitaryLift.Dom n × UnitaryLift.Dom n → ℝ) (K A : ℝ) (hK : 0 ≤ K) (hA : 1 ≤ A) (hg : ∀ p ∈ B, g p ≤ K * A ^ dominantPairSize p) :
    ∑ p ∈ B, g p ≤ K * sig n * (2 * A) ^ L := by
  have hs : Summable fun p : UnitaryLift.Dom n × UnitaryLift.Dom n => (1 / 2 : ℝ) ^ dominantPairSize p := summable_half_pow_sum_add_sum n
  have h2A : 1 ≤ 2 * A := by linarith
  calc ∑ p ∈ B, g p ≤ ∑ p ∈ B, K * (2 * A) ^ L * (1 / 2 : ℝ) ^ dominantPairSize p := Finset.sum_le_sum fun p hp => by
        refine (hg p hp).trans ?_
        have e : A ^ dominantPairSize p = (2 * A) ^ dominantPairSize p * (1 / 2 : ℝ) ^ dominantPairSize p := by
          rw [← mul_zpow]; congr 1; ring
        rw [e, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (zpow_nonneg (by norm_num) _)
        exact zpow_le_zpow_right₀ h2A (hB p hp)
    _ = K * (2 * A) ^ L * ∑ p ∈ B, (1 / 2 : ℝ) ^ dominantPairSize p := by rw [Finset.mul_sum]
    _ ≤ K * (2 * A) ^ L * sig n := by
        refine mul_le_mul_of_nonneg_left (hs.sum_le_tsum B fun p _ => zpow_nonneg (by norm_num) _) ?_
        exact mul_nonneg hK (zpow_nonneg (by linarith) _)
    _ = K * sig n * (2 * A) ^ L := by ring

theorem mix_bd2 (n : ℕ) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (p : UnitaryLift.Dom n × UnitaryLift.Dom n) (θ : Fin (2 * n) → ℝ),
    ‖SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ≤ C₂ * ((2 : ℝ) ^ (2 * n + 1)) ^ dominantPairSize p := by
  obtain ⟨C₂, C₂0, hC₂⟩ := schur_mix_bd n (by norm_num : (1 : ℝ) < 2)
  refine ⟨C₂, C₂0, fun p θ => (hC₂ p.1 p.2 _ (norm_snocInvProd_torusExp θ)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ C₂0
  rw [prod_zpow_eq_zpow_sum_real _ _ (by norm_num), prod_zpow_eq_zpow_sum_real _ _ (by norm_num), zpow_pow_comm, dominantPairSize, zpow_add₀ (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (by positivity) _)
  exact zpow_le_zpow_left₀ (Finset.sum_nonneg fun i _ => WhittakerFunctionals.Dom.nonneg p.1 i) (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem norm_sum_mixedSchur_le {n : ℕ} (C₀ : ℝ) (C₀0 : 0 ≤ C₀) (hC₀ : ∀ (μ : UnitaryLift.Dom n) (Y : ℝ), 0 < Y → ∀ y : Fin n → ℂ,
    (∀ i, ‖y i‖ ≤ Y) → ‖SymplecticTransfer.schur μ.1 y‖ ≤ C₀ * (2 * Y) ^ (∑ i, μ.1 i))
    (C₂ : ℝ) (C₂0 : 0 ≤ C₂) (hC₂ : ∀ (p : UnitaryLift.Dom n × UnitaryLift.Dom n) (θ : Fin (2 * n) → ℝ),
      ‖SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ≤ C₂ * ((2 : ℝ) ^ (2 * n + 1)) ^ dominantPairSize p)
    (Yb : ℝ) (hYb : 1 ≤ Yb) (u0 u1 : Fin n → ℂ) (hu0 : ∀ i, ‖u0 i‖ ≤ Yb) (hu1 : ∀ i, ‖u1 i‖ ≤ Yb)
    (S S' : Finset (Fin (2 * n + 1) × Fin n)) (B : Finset (UnitaryLift.Dom n × UnitaryLift.Dom n)) (L : ℤ) (hB : ∀ p ∈ B, dominantPairSize p ≤ L)
    (θ : Fin (2 * n) → ℝ) :
    ‖∑ p ∈ B, conj (SymplecticTransfer.schur p.1.1 u0 * SymplecticTransfer.schur p.2.1 u1) *
        conj (mS S θ * mS' S' θ * SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))‖ ≤
      C₀ ^ 2 * C₂ * sig n * (2 * (2 * Yb * (2 : ℝ) ^ (2 * n + 1))) ^ L := by
  refine (norm_sum_le _ _).trans (box_sum_bd B L hB _ _ _ (by positivity) ?_ fun p _ => ?_)
  · have : (1 : ℝ) ≤ 2 ^ (2 * n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  · rw [norm_mul, Complex.norm_conj, Complex.norm_conj, norm_mul, norm_mul, norm_mul, norm_subsetMonomialSU, norm_mS', one_mul,
      one_mul]
    have a1 := hC₀ p.1 Yb (by linarith) u0 hu0
    have a2 := hC₀ p.2 Yb (by linarith) u1 hu1
    have a3 := hC₂ p θ
    calc ‖SymplecticTransfer.schur p.1.1 u0‖ * ‖SymplecticTransfer.schur p.2.1 u1‖ * ‖SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ≤
          (C₀ * (2 * Yb) ^ (∑ i, p.1.1 i)) * (C₀ * (2 * Yb) ^ (∑ i, p.2.1 i)) *
            (C₂ * ((2 : ℝ) ^ (2 * n + 1)) ^ dominantPairSize p) := by
          refine mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) ?_) a3 (norm_nonneg _) ?_
          · exact mul_nonneg C₀0 (zpow_nonneg (by linarith) _)
          · exact mul_nonneg (mul_nonneg C₀0 (zpow_nonneg (by linarith) _)) (mul_nonneg C₀0 (zpow_nonneg (by linarith) _))
      _ = C₀ ^ 2 * C₂ * (2 * Yb * (2 : ℝ) ^ (2 * n + 1)) ^ dominantPairSize p := by
          have h1 : (2 * Yb) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
          rw [mul_zpow (2 * Yb) ((2 : ℝ) ^ (2 * n + 1)) (dominantPairSize p), dominantPairSize, zpow_add₀ h1, zpow_add₀ h2]; ring

theorem continuedMeanSU_split {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (y0 y1 x0 x1 : Fin n → ℂ) :
    ContinuedMeanSU n sp ζ y0 y1 x0 x1 f = (((2 * n + 1).factorial : ℕ) : ℂ)⁻¹ * RootFactorSU ζ y0 y1 x0 x1 *
      ∑ o ∈ (Finset.univ : Finset (Finset (Fin (2 * n + 1) × Fin n))) ×ˢ
          (Finset.univ : Finset (Finset (Fin (2 * n + 1) × Fin n))),
        numeratorCoeffSU ζ x0 x1 o.1 o.2 * ∑ p ∈ dominantWeightPairsUpTo n (e + o.1.card + o.2.card : ℕ),
          (SymplecticTransfer.schur p.1.1 (fun i => ζ * y0 i) * SymplecticTransfer.schur p.2.1 (fun i => conj ζ * y1 i)) * TorusIntegralSU n sp f o.1 o.2 p := by
  rw [continuedMeanSU_fin hsp ζ hζ e f hf]
  congr 1
  rw [Finset.sum_product]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => ?_
  have hsub : dominantWeightPairsUpTo n (e + S.card + S'.card : ℕ) ⊆ dominantWeightPairsUpTo n (e + 2 * Fintype.card (Fin (2 * n + 1) × Fin n) : ℕ) := by
    intro p hp
    rw [mem_dominantWeightPairsUpTo] at hp ⊢
    refine hp.trans ?_
    have a1 := Finset.card_le_univ S
    have a2 := Finset.card_le_univ S'
    push_cast; omega
  rw [← Finset.sum_subset hsub fun p hp hp' => ?_]
  · exact Finset.sum_congr rfl fun p _ => by ring
  · rw [mem_dominantWeightPairsUpTo, not_le] at hp'
    rw [torusIntegralSU_eq_zero_of_lt hsp ζ hζ e f hf S S' p (by exact_mod_cast hp')]; ring

theorem norm_numeratorCoeffSU_le {n : ℕ} (ζ : ℂ) (hζ : ‖ζ‖ = 1) (Xb : ℝ) (hXb : 0 ≤ Xb) (x0 x1 : Fin n → ℂ) (hx0 : ∀ i, ‖x0 i‖ ≤ Xb)
    (hx1 : ∀ i, ‖x1 i‖ ≤ Xb) (S S' : Finset (Fin (2 * n + 1) × Fin n)) :
    ‖numeratorCoeffSU ζ x0 x1 S S'‖ ≤ Xb ^ (S.card + S'.card) := by
  unfold numeratorCoeffSU
  rw [norm_mul, norm_prod, norm_prod, pow_add]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hXb _)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by rw [norm_neg, norm_mul, hζ, one_mul]; exact hx0 _
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
      rw [norm_neg, norm_mul, Complex.norm_conj, hζ, one_mul]; exact hx1 _

end ArtinGaloisProofs.a12_l7n_triv7
