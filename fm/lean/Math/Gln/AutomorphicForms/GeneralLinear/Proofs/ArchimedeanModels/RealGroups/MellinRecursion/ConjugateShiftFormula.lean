import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.WhittakerSpaces

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem cj_cj_add_e1 (ξ : CharacterEntry) : cj (cj ξ + e1 𝕜) = ξ + e1b 𝕜 := by
  apply Prod.ext
  · simp [cj, e1, e1b]; ring
  · simp [cj, e1, e1b]

theorem conj_holExponent_add_half (ξ : CharacterEntry) : conj (rA 𝕜 (cj ξ) + (l : ℂ) / 2) = rB 𝕜 ξ + (l : ℂ) / 2 := by
  rw [map_add, conj_holExponent_conjParameter, map_div₀, map_natCast, map_ofNat]

theorem conj_prod_map_conj_add (p' : Multiset ℂ) (u : ℂ) : conj (((p'.map conj).map (u + ·)).prod) = (p'.map (conj u + ·)).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}

theorem unitsIntegral_const_mul (k : 𝕜ˣ → ℂ) (c : ℂ) : UnitsIntegral μ (fun t => c * k t) = c * UnitsIntegral μ k := by
  unfold UnitsIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only; split_ifs <;> ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop} {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ} {p p' : Multiset ℂ} {kL kR : 𝕜ˣ → ℂ}
  (hS : WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR)
  (hf : ∀ v ∈ 𝒱, SmoothAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) ∧ ∀ p g, fld p (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R p v) g + (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z v g)
  {σ₀ : ℝ} (hi : ∀ v ∈ 𝒱, ∀ (i : ℤ) (s : ℂ), σ₀ < s.re → IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t)

include hS hf in
theorem mellin_wordCombination_eq {v : X} (hv : v ∈ 𝒱) (S S' : Finset (List (WordLetter (1 + l)))) (κ : List (WordLetter (1 + l)) → ℂ) (c : ℂ) (h : wordSupport (wordCombination₂ (dd 𝕜) z S fun w => c * κ w) ⊆ S') (η : CharacterEntry) :
    DiagonalMellinTransform μ R ℓ z (Wcv R S' (cf (wordCombination₂ (dd 𝕜) z S fun w => c * κ w)) v) η = c * UnitsIntegral μ fun t => (∑ w ∈ S, κ w * wordDerivative w (TwistedWhittakerCoefficient R ℓ z v) (a1 t)) * ch η t := by
  unfold DiagonalMellinTransform
  rw [wordCombinationVector_eq_eval v _ S' h, ← unitsIntegral_const_mul]
  congr 1
  funext t
  rw [← sum_wordDeriv_whittaker_eq_combination hS.toSmoothVectorSpace (fun v hv => (hf v hv).2) hv, ← mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

variable {S : Finset (List (WordLetter (1 + l)))} {q : ℕ → Fin l → List (WordLetter (1 + l)) → ℂ} {q₀ : ℕ → List (WordLetter (1 + l)) → ℂ}

include hS hf hi in
theorem line1 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hμ : μ.IsAddHaarMeasure) (hmib : MellinIntegrationByParts) (he : FirstRowFieldsOnWhittakerFunction) (h00 : UpperBlockRestrictionSmooth) (hl : 0 < l) (hrow : Row 𝕜 l S q q₀)
    {v : X} (hv : v ∈ 𝒱) (ξ : CharacterEntry) (hξ : σ₀ < ξ.2.re) :
    (p.map (rA 𝕜 ξ + (l : ℂ) / 2 + ·)).prod * DiagonalMellinTransform μ R ℓ z v ξ = ∑ j ∈ Finset.range (l + 1), (rA 𝕜 ξ + (l : ℂ) / 2) ^ j *
      (2 * Real.pi * I * cc (1 : 𝕜) * UnitsIntegral μ fun t => (∑ w ∈ S, q j ⟨0, hl⟩ w * wordDerivative w (TwistedWhittakerCoefficient R ℓ z v) (a1 t)) * ch (ξ + e1 𝕜) t) :=
  TT (gd1 hS hf hi) hch hμ hmib he h00 hl hrow ⟨v, hv, rfl⟩ ξ hξ _ ((hS.ia v hv).2.2 _)

include hS hf hi in
theorem line2 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hμ : μ.IsAddHaarMeasure) (hmib : MellinIntegrationByParts) (he : FirstRowFieldsOnWhittakerFunction) (h00 : UpperBlockRestrictionSmooth) (hl : 0 < l) (hrow : Row 𝕜 l S q q₀)
    {v : X} (hv : v ∈ 𝒱) (ξ : CharacterEntry) (hξ : σ₀ < ξ.2.re) :
    (p'.map (rB 𝕜 ξ + (l : ℂ) / 2 + ·)).prod * DiagonalMellinTransform μ R ℓ z v ξ = ∑ j ∈ Finset.range (l + 1), (rB 𝕜 ξ + (l : ℂ) / 2) ^ j *
      (conj (2 * Real.pi * I * cc (-1 : 𝕜)) * UnitsIntegral μ fun t => (∑ w ∈ S, conj (q j ⟨0, hl⟩ w) * wordDerivative w (TwistedWhittakerCoefficient R ℓ z v) (a1 t)) * ch (ξ + e1b 𝕜) t) := by
  have E := TT (gd2 hS hf hi) hch hμ hmib he h00 hl hrow ⟨v, hv, rfl⟩ (cj ξ) (by simpa [cj] using hξ) _ ((hS.ib v hv).2.2 _)
  have E2 := congrArg conj E
  rw [map_mul, conj_prod_map_conj_add, conj_holExponent_add_half, ← (unitsIntegral_conj μ _).1, map_sum] at E2
  have e1 : (fun t : 𝕜ˣ => conj (conj (TwistedWhittakerCoefficient R ℓ z v (a1 t)) * ch (cj ξ) t)) = fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch ξ t := by
    funext t; rw [map_mul, conj_conj, conj_character_eq, conjParameter_conjParameter₆]
  rw [e1] at E2
  refine E2.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_mul, map_pow, conj_holExponent_add_half, map_mul, ← (unitsIntegral_conj μ _).1]
  congr 3
  funext t
  rw [map_mul, conj_character_eq, cj_cj_add_e1, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, wdk_comp_conj, conj_conj]

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
