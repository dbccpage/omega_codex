import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.WeightOrthogonality
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.Projector
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.InvolutionSwap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.TraceCount
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.RankTwo
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.Existence

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem orderTwentyOneChar_ne_zero {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ)
    (a : F) (ha : a ≠ 0) : χ a ≠ 0 := by
  obtain ⟨_, h1, hm, _⟩ := hχ
  intro h
  have : χ (a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ ha, h1]
  rw [hm, h, zero_mul] at this
  exact zero_ne_one this

theorem kloostermanRankTwo_holds : KloostermanRankTwo := by
  intro l _ hl F _ _ _ hF ψ χ hψ hχ c d hd hSys hCnt
  classical
  obtain ⟨E, _, _, _, ι, hE⟩ := exists_finite_padic_extension_containing_characters l ψ χ
  let _ : TopologicalSpace E := moduleTopology ℚ_[l] E
  have : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  obtain ⟨M, _, _, _, _, ρ, τ, io, hρτ, hρio, hioτ, hcont, hin, hfr⟩ := hSys
  have hWt : ∀ h : ShiftScaleGroup 2 F, ∃ e : E, algebraMap E (AlgebraicClosure E) e = ι (KloostermanWeight χ h) := by
    intro h
    obtain ⟨e₁, he₁⟩ := (hE ((h.2⁻¹ : Fˣ) : F)).2
    refine ⟨(-1) ^ (Multiplicative.toAdd h.1).val * e₁, ?_⟩
    rw [map_mul, he₁, map_pow, map_neg, map_one, KloostermanWeight, map_mul, map_pow, map_neg, map_one]
  choose θ hθ using hWt
  have hθm : ∀ h k, θ (h * k) = θ h * θ k := fun h k =>
    (algebraMap E (AlgebraicClosure E)).injective (by
      rw [map_mul, hθ, hθ, hθ, kloostermanWeight_mul χ hχ, map_mul])
  let b := Module.finBasis ℤ_[l] M
  let Φ := AutMatrixBaseChange (E := E) b
  let T : ShiftScaleGroup 2 F →* Matrix (Fin (Module.finrank ℤ_[l] M)) (Fin (Module.finrank ℤ_[l] M)) E :=
    Φ.comp τ
  let R := Φ.comp ρ
  let I := Φ io
  let σ : ShiftScaleGroup 2 F → ShiftScaleGroup 2 F := fun h => (h.1, h.2⁻¹)
  have hσ : Function.Involutive σ := fun h => by simp [σ]
  let cc : E := (Fintype.card (ShiftScaleGroup 2 F) : E)⁻¹
  let P := cc • ∑ h, θ h • T h
  let Q := cc • ∑ h, θ (σ h) • T h
  have hn : (Fintype.card (ShiftScaleGroup 2 F) : E) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hP : P * P = P := character_average_mul_self T θ hθm hn
  have hRP : ∀ g, R g * P = P * R g := fun g =>
    mul_comm_smul_sum_character_smul T θ (R g) (fun h => by
      show Φ (ρ g) * Φ (τ h) = Φ (τ h) * Φ (ρ g)
      rw [← map_mul, ← map_mul, hρτ]) cc
  have hIP : I * P = Q * I := mul_weightedSum_eq_of_involutive T θ I σ hσ (fun h => by
      show Φ io * Φ (τ h) = Φ (τ (σ h)) * Φ io
      rw [← map_mul, ← map_mul, hioτ]) cc
  have hsum : ∑ k, θ (σ k) * θ k⁻¹ = 0 := by
    apply (algebraMap E (AlgebraicClosure E)).injective
    rw [map_zero, map_sum]
    simp_rw [map_mul, hθ, ← map_mul]
    rw [← map_sum, sum_kloostermanWeight_swap_mul_inv hF χ hχ, map_zero]
  have hQP : Q * P = 0 := weightedSum_mul_weightedSum_eq_zero T θ (fun h => θ (σ h)) hθm cc cc hsum
  have hInert : ∀ g, (∀ x, io (ρ g x - x) + (ρ g x - x) = 0) → IdempotentRangeCompression P (R g) = 1 :=
    fun g hg => idempotent_compression_eq_one P Q I (R g) hP hQP hIP (hRP g) (autMatrixBaseChange_of_involution_relation b io (ρ g) hg)
  have htrP : ∀ t₀ : F, c + d * t₀ ≠ 0 → ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∃ α β : AlgebraicClosure ℚ,
        α + β = -TwistedKloostermanSum ψ χ ((c + d * t₀) ^ 21) ∧ α * β = 64 * χ ((c + d * t₀) ^ 21) ∧
        ∀ m : ℕ, 1 ≤ m → algebraMap E (AlgebraicClosure E) (Matrix.trace (R g ^ m * P)) =
          ι α ^ m + ι β ^ m := by
    intro t₀ h0 w hw hv g hg
    obtain ⟨α, β, hs, hp, hm⟩ := hCnt (c + d * t₀) h0
    refine ⟨α, β, hs, hp, fun m hm1 => ?_⟩
    rw [trace_mul_smul_sum_character_smul]
    refine isotypic_trace_of_kloostermanFixedPointCount χ ι θ hθ (c + d * t₀) m α β (hm m hm1) _ fun h => ?_
    have e : R g ^ m * T h = Φ (ρ g ^ m * τ h) := by
      rw [map_mul, map_pow]; rfl
    rw [e, autMatrixBaseChange_trace, hfr t₀ h0 w hw hv g hg m hm1 h]
    simp [map_sub, map_natCast, map_one]
  by_cases hex : ∃ t₀ : F, c + d * t₀ ≠ 0 ∧ ∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 ∧
      ∃ g, HE.FrobAt g w
  · obtain ⟨t₀, h0, w, hw, hv, g, hg⟩ := hex
    obtain ⟨α, β, -, hp, hm⟩ := htrP t₀ h0 w hw hv g hg
    have huv : ι α * ι β ≠ 0 := by
      rw [← map_mul, hp, map_ne_zero]
      exact mul_ne_zero (by norm_num) (orderTwentyOneChar_ne_zero χ hχ _ (pow_ne_zero _ h0))
    have h2 := finrank_idempotentRange_eq_two (algebraMap E (AlgebraicClosure E)) R P hP hRP g (ι α) (ι β) huv hm
    obtain ⟨V, hVc, hVO, hV1, hVtr⟩ := kloostermanIntegralRep_exists l b ρ hcont P hP hRP h2
    refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, V,
      ⟨hVc, hVO, fun w hw hz g hg => hV1 g (hInert g (hin w hw hz g hg))⟩, ?_⟩
    intro t₁ h1 w' hw' hv' g' hg'
    obtain ⟨α', β', hs', hp', hm'⟩ := htrP t₁ h1 w' hw' hv' g' hg'
    have k1 : algebraMap E (AlgebraicClosure E) (Matrix.trace (V g' : Matrix (Fin 2) (Fin 2) E)) =
        ι α' + ι β' := by
      have := hm' 1 le_rfl
      have e : Matrix.trace (R g' ^ 1 * P) = Matrix.trace ((V g' : Matrix (Fin 2) (Fin 2) E) ^ 1) :=
        (hVtr g' 1).symm
      rw [e, pow_one, pow_one, pow_one] at this
      exact this
    have k2 : algebraMap E (AlgebraicClosure E) (Matrix.trace ((V g' : Matrix (Fin 2) (Fin 2) E) *
        (V g' : Matrix (Fin 2) (Fin 2) E))) = ι α' ^ 2 + ι β' ^ 2 := by
      have := hm' 2 (by norm_num)
      have e : Matrix.trace (R g' ^ 2 * P) = Matrix.trace ((V g' : Matrix (Fin 2) (Fin 2) E) ^ 2) :=
        (hVtr g' 2).symm
      rw [e, sq] at this
      exact this
    unfold HE.tau
    rw [map_trace_sq_div_det_eq _ _ _ _ k1 k2, ← map_add, ← map_mul, hs', hp', NormalizedKloostermanSq, map_div₀, map_pow,
      map_neg, neg_sq]
  · refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, 1,
      ⟨fun i j => continuous_const, fun g i j => ?_, fun w _ _ g _ => rfl⟩, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simpa using isPadicIntIntegral_algebraMap_coe (E := E) l 1
      · simpa [hij] using isPadicIntIntegral_algebraMap_coe (E := E) l 0
    · intro t₁ h1 w hw hv g hg
      exact absurd ⟨t₁, h1, w, hw, hv, g, hg⟩ hex

end G
end PadicSections
