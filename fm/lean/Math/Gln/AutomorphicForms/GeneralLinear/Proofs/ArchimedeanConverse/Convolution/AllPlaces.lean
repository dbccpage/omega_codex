import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Convolution.CoefficientTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanConvolutionFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {n : ℕ}

theorem coeff_mul_placeEmbed_eq (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {Θ κ : G k n → ℂ} {w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ} (h : WhittakerFactorsAtInfinity A 1 Θ κ w) (τ : k →+* ℂ) (y : G k n) (x : GL (Fin n) (EE k))
    (hy : glInfiniteComponent y = 1) (x' : GL (Fin n) ℝ) :
    co 1 0 Θ (y * jE x * jA A τ x') = w τ (A.gI τ x * x') * (κ y * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x)) := by
  have h1 := h.2 y (x * A.infinitePlaceEmbedding₃ τ x') hy
  rw [Int.cast_one, map_mul, ← mul_assoc] at h1
  have e : (jA A τ x' : G k n) = jE (A.infinitePlaceEmbedding₃ τ x') := rfl
  rw [e, h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), map_mul, GeneralLinearForms.Proofs₂.FactorizationKernelMean.realComponent_realEmbed, if_pos rfl]
  have e2 : ∏ i ∈ Finset.univ.erase τ, w i (A.gI i (x * A.infinitePlaceEmbedding₃ τ x')) = ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x) :=
    Finset.prod_congr rfl fun i hi => by
      rw [map_mul, GeneralLinearForms.Proofs₂.FactorizationKernelMean.realComponent_realEmbed, if_neg (Finset.ne_of_mem_erase hi), mul_one]
  rw [e2]; ring

theorem prod_update_eq_mul_prod_erase₃ (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (v : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) (EE k)) :
    ∏ i, Function.update w τ v i (A.gI i x) = v (A.gI τ x) * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem forall_update_embedding {P : (k →+* ℂ) → (GL (Fin n) ℝ → ℂ) → Prop} {w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ} (h : ∀ τ, P τ (w τ)) (τ : k →+* ℂ) {v} (hv : P τ v) :
    ∀ τ', P τ' (Function.update w τ v τ') := fun τ' => by
  by_cases e : τ' = τ
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact h τ'

theorem main : ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → StabilityUnderRealConvolution → FactorisableVectorConvolution := by
  intro hP hJ k _ _ _ _ A n S M a β κ w Θ _ h
  obtain ⟨⟨r0, hmg⟩, hq, hz, hsat, hgg, hmd, hlev, hfct, hκ, hw⟩ := h
  choose ω hω using hz
  obtain ⟨r', H⟩ := hJ k A n r0
  obtain ⟨H1, _, H3⟩ := H S M a β ω Θ ⟨hmg, hq, hω, fun u hu => (hsat u hu).1, hgg, hlev⟩
  obtain ⟨r1, C1, hb⟩ := w_bd_all (fun τ => (hw τ).1.1.1)
  refine ⟨max r' r1, ⟨|C1|, fun τ x => (hb τ x).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (groupNorm_ge_one x) (le_max_right _ _)) (pow_nonneg (zero_le_one.trans (groupNorm_ge_one x)) _) (abs_nonneg _))⟩,
    fun τ κ₁ hm hI hW hG => ⟨?_, fun x₀ => ?_⟩⟩
  · obtain ⟨c1, c2, _⟩ := H3 τ κ₁ hm (igc_mul_bn_pow_of_le hm (le_max_left _ _) hI)
    refine ⟨⟨r0, c1.1⟩, c1.2.1, fun z => ⟨ω z, c1.2.2.1 z⟩, fun u hu => ⟨c1.2.2.2.1 u hu, (hsat u hu).2⟩, c1.2.2.2.2.1, hmd, c1.2.2.2.2.2,
      ⟨hfct.1, fun y x hy => ?_⟩, hκ, forall_update_embedding (P := fun τ v => WCc 1 v ∧ GG volume (MonoidHom.id _) (β τ) v) hw τ ⟨hW, hG⟩⟩
    rw [Int.cast_one, c2, prod_update_eq_mul_prod_erase₃]
    simp only [coeff_mul_placeEmbed_eq A hfct τ y x hy]
    have e : (fun x' => w τ (A.gI τ x * x') * (κ y * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x)) * κ₁ x') =
        fun x' => (w τ (A.gI τ x * x') * κ₁ x') * (κ y * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x)) := by funext x'; ring
    rw [e, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    unfold cvR; ring
  · have c1 := H1 τ x₀
    refine ⟨⟨r0, c1.1⟩, c1.2.1, fun z => ⟨ω z, c1.2.2.1 z⟩, fun u hu => ⟨c1.2.2.2.1 u hu, (hsat u hu).2⟩, c1.2.2.2.2.1, hmd, c1.2.2.2.2.2,
      ⟨hfct.1, fun y x hy => ?_⟩, hκ, forall_update_embedding (P := fun τ v => WCc 1 v ∧ GG volume (MonoidHom.id _) (β τ) v) hw τ
        ⟨wcc_comp_mul_right (hw τ).1 x₀, (hP ℝ volume GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR n _ (MonoidHom.id _) (β τ) (w τ) (hw τ).2).2.1 x₀⟩⟩
    rw [Int.cast_one, coeff_comp_mul_right, prod_update_eq_mul_prod_erase₃, coeff_mul_placeEmbed_eq A hfct τ y x hy]; ring

end GeneralLinearForms.Proofs₂.ArchimedeanConvolutionFactor
