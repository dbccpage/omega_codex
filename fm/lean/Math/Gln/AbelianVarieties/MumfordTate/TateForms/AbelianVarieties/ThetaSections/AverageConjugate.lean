import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.RationalVectors

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem average_eq_sum_signedTranslation (m : ℕ) (b : Fin (g + g) → ℝ) (F : (Fin (g + g) → ℝ) → ℂ) :
    avg m b F = ∑ l : Fin (g + g) → Fin m, signedTranslation (finVectorToInt l) (tr b F) := by
  unfold avg signedTranslation integerVectorSign
  apply Finset.sum_congr rfl; intro l _
  have hz : (fun i => ((l i : ℕ) : ℝ)) = zr (finVectorToInt l) := by funext i; simp [zr, finVectorToInt]
  rw [hz]; rfl

theorem translate_sum_signedTranslation {m : ℕ} (hm : Even m) (h0 : m ≠ 0) {H : (Fin (g + g) → ℝ) → ℂ}
    (hper : ∀ k, tr (zr (m • k)) H = H) (j : Fin (g + g) → ℤ) :
    tr (zr j) (∑ l : Fin (g + g) → Fin m, signedTranslation (finVectorToInt l) H) =
      (-1 : ℂ) ^ (fs j ⬝ᵥ sn j) • ∑ l : Fin (g + g) → Fin m, signedTranslation (finVectorToInt l) H := by
  rw [translate_eq_sign_smul_signedTranslation, signedTranslation_sum]
  simp_rw [signedTranslation_signedTranslation]
  have := sum_shift_of_periodic₂ h0 (fun v => signedTranslation v H) (signedTranslation_add_even_smul hm hper) j
  rw [this]; rfl

variable {Ω : Mat ℂ g} {F F' : (Fin (g + g) → ℝ) → ℂ} {m N : ℕ}
theorem exists_avg_eq (hF : Facts g) (h : Sieg Ω) (hm : Even m) (h0 : m ≠ 0) (hs : IsSec Ω F)
    (hp : ∀ l, tr (zr (m • l)) F = F) (hne : F ≠ 0) :
    ∃ (s : Fin (g + g) → ℤ) (a : ℂ), a ≠ 0 ∧ avg m (rr m s) F = a • thetaConstantWithChar Ω := by
  have hrep : ∀ s, ∃ c : ℂ, avg m (rr m s) F = c • thetaConstantWithChar Ω := by
    intro s
    apply hF.uniq Ω _ h
    · rw [average_eq_sum_signedTranslation]
      apply isSection_sum; intro l _
      unfold signedTranslation
      exact isSection_smul₂ _ (hF.trans Ω _ _ h (hF.trans Ω _ _ h hs))
    · intro j
      rw [average_eq_sum_signedTranslation]
      exact translate_sum_signedTranslation hm h0 (translate_rationalPoint_periodic h0 hp s) j
  by_contra hcon
  push_neg at hcon
  have hz : ∀ s, avg m (rr m s) F = 0 := by
    intro s
    obtain ⟨c, hc⟩ := hrep s
    by_cases hc0 : c = 0
    · rw [hc, hc0, zero_smul]
    · exact absurd hc (hcon s c hc0)
  have horth := sum_translation_conj_sum_signedTranslation h0 F
  simp_rw [← average_eq_sum_signedTranslation, hz, translate_zero_function, Finset.sum_const_zero] at horth
  apply hne
  have hm' : ((m : ℂ) ^ (g + g)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast h0)
  exact (smul_eq_zero.mp horth.symm).resolve_left hm'
theorem avg_conj (hF : Facts g) (h : Sieg Ω) (hm : Even m) (h0 : m ≠ 0) (hN : N ≠ 0)
    (hs : IsSec Ω F') (hp : ∀ l, tr (zr (m • l)) F' = F') {M : ℝ} (hM : ∀ x, ‖F' x‖ ≤ M)
    {σ U χ} (hc : Conj σ (m * N) F F' U χ) (s : Fin (g + g) → ℤ) :
    ∃ G, SignSec Ω G ∧ (∀ x, ‖G x‖ ≤ m ^ (g + g) * M) ∧ Conj σ N (avg m (rr m s) F) G U χ := by
  have hmN : m * N ≠ 0 := mul_ne_zero h0 hN
  obtain ⟨H', hH'⟩ : ∃ H', H' = tr (rr m (U *ᵥ s)) F' := ⟨_, rfl⟩
  have hcH : Conj σ (m * N) (tr (rr m s) F) H' U χ := by
    have := hc.tr hmN ((N : ℤ) • s)
    rw [ratVector_mul_smul h0 hN, Matrix.mulVec_smul, ratVector_mul_smul h0 hN] at this
    rw [hH']; exact this
  have hper' : ∀ k, tr (zr (m • k)) H' = H' := by rw [hH']; exact translate_rationalPoint_periodic h0 hp (U *ᵥ s)
  have hsH' : IsSec Ω H' := by rw [hH']; exact hF.trans Ω _ _ h hs
  refine ⟨∑ l : Fin (g + g) → Fin m, integerVectorSign (finVectorToInt l) • tr (zr (U *ᵥ finVectorToInt l)) H',
    ⟨?_, ?_⟩, ?_, ?_⟩
  · apply isSection_sum; intro l _
    exact isSection_smul₂ _ (hF.trans Ω _ _ h hsH')
  · intro j
    have hco := hc.coprime hmN
    obtain ⟨j', t, hjt⟩ := exists_mulVec_eq_add_smul_of_isCoprime_det hco.2 j
    have hχ := odd_of_isCoprime_two_mul hco.1
    have hD : ∀ i k, (2 : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i k := by
      unfold Conj at hc
      exact fun i k => dvd_trans ⟨((m * N : ℕ) : ℤ) ^ 2, rfl⟩ (hc.2.2 i k)
    obtain ⟨f, hf⟩ : ∃ f : (Fin (g + g) → ℤ) → (Fin (g + g) → ℝ) → ℂ,
        f = fun v => (integerVectorSign v * integerVectorSign (U *ᵥ v)) • signedTranslation (U *ᵥ v) H' := ⟨_, rfl⟩
    have hG : (∑ l : Fin (g + g) → Fin m, integerVectorSign (finVectorToInt l) • tr (zr (U *ᵥ finVectorToInt l)) H') =
        ∑ l : Fin (g + g) → Fin m, f (finVectorToInt l) := by
      apply Finset.sum_congr rfl; intro l _
      rw [hf, translate_eq_sign_smul_signedTranslation, smul_smul]
    have hfper : ∀ v k, f (v + m • k) = f v := by
      intro v k
      rw [hf]
      simp only
      rw [mulVec_add, Matrix.mulVec_smul, integerVectorSign_add_even_smul hm, integerVectorSign_add_even_smul hm, signedTranslation_add_even_smul hm hper']
    have hκ : integerVectorSign j' * integerVectorSign (U *ᵥ j') * (integerVectorSign j' * integerVectorSign (U *ᵥ j')) = 1 := by
      rw [show ∀ x y : ℂ, x * y * (x * y) = (x * x) * (y * y) from fun _ _ => by ring,
        integerVectorSign_mul_self, integerVectorSign_mul_self, one_mul]
    have hstep : ∀ v, signedTranslation j (f v) =
        (integerVectorSign j' * integerVectorSign (U *ᵥ j')) • f (j' + v) := by
      intro v
      rw [hf]
      simp only
      rw [signedTranslation_smul, signedTranslation_signedTranslation, smul_smul]
      have hv : j + U *ᵥ v = U *ᵥ (j' + v) + m • (-t) := by
        rw [mulVec_add, hjt, smul_neg]; abel
      rw [hv, signedTranslation_add_even_smul hm hper']
      congr 1
      rw [integerVectorSign_add_mul_mulVec_add hχ hD j' v, ← mul_assoc, hκ, one_mul]
    have hrhoG : signedTranslation j (∑ l : Fin (g + g) → Fin m, f (finVectorToInt l)) =
        (integerVectorSign j' * integerVectorSign (U *ᵥ j')) • ∑ l : Fin (g + g) → Fin m, f (finVectorToInt l) := by
      rw [signedTranslation_sum]
      simp_rw [hstep]
      rw [← Finset.smul_sum, sum_shift_of_periodic₂ h0 f hfper j']
    refine ⟨integerVectorSign j * (integerVectorSign j' * integerVectorSign (U *ᵥ j')), ?_, ?_⟩
    · rw [sq, show ∀ x y : ℂ, x * y * (x * y) = (x * x) * (y * y) from fun _ _ => by ring,
        integerVectorSign_mul_self, hκ, one_mul]
    · rw [hG, translate_eq_sign_smul_signedTranslation, hrhoG, smul_smul]
  · intro x
    rw [Finset.sum_apply]
    calc ‖∑ l : Fin (g + g) → Fin m, (integerVectorSign (finVectorToInt l) • tr (zr (U *ᵥ finVectorToInt l)) H') x‖
        ≤ ∑ l : Fin (g + g) → Fin m, M := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_integerVectorSign, one_mul, norm_translate_apply, hH',
            norm_translate_apply]
          exact hM _
      _ = m ^ (g + g) * M := by simp [Fintype.card_fun]
  · rw [average_eq_sum_signedTranslation]
    have hterm : ∀ l : Fin (g + g) → Fin m, Conj σ N (tr (zr (finVectorToInt l)) (tr (rr m s) F))
        (tr (zr (U *ᵥ finVectorToInt l)) H') U χ := by
      intro l
      have := hcH.tr hmN (((m * N : ℕ) : ℤ) • finVectorToInt l)
      rw [ratVector_smul_self hmN, Matrix.mulVec_smul, ratVector_smul_self hmN] at this
      exact this.of_dvd hmN (dvd_mul_left N m)
    have h0c := hcH.of_dvd hmN (dvd_mul_left N m)
    have := conj_sum_smul Finset.univ h0c (fun l => integerVectorSign (finVectorToInt l))
      (fun l => ringEquiv_apply_integerVectorSign σ _) _ _ hterm
    simpa only [signedTranslation] using this

end MumfordTateTateForms
