import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalPieces
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitLocalValueScaling
open ArtinGalois.EllipticWhittakerLocal

section
variable {x : LocalCorrespondence.LF}

lemma ev_smul {n : ℕ} (c : ℂ) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * W g) M = c * LocalCorrespondence.ev W M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

lemma unipotentQuotientIntegral_const_mul₄ (D : LocalCorrespondence.Ms x) {m : ℕ} (c : ℂ) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => c * f g) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  simp_rw [ev_smul, integral_const_mul]
  rw [← tsum_mul_left]
  congr 1; funext a; ring

lemma kirillovPairingMeasure_const_mul_left (D : LocalCorrespondence.Ms x) {m : ℕ} (c : ℂ) (W W₁ : x.G (m + 1) → ℂ) :
    kirD D (fun g => c * W g) W₁ = c * kirD D W W₁ := by
  unfold kirD
  simp_rw [ev_smul, mul_assoc]
  exact unipotentQuotientIntegral_const_mul₄ D c _

lemma const_mul_mem_whittakerModel {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (c : ℂ) (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ) :
    (fun g => c * W g) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨c • Λ, a, ?_, ?_⟩
  · intro u hu h1 b
    simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu h1 b]; ring
  · funext g; simp
end

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

lemma det_upperUnitriangular {n : ℕ} (b : QL.Tri n → Q.x.K) : (Q.uT b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.uT]
  · intro i j hij
    have h1 : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
    have h2 : ¬ i < j := fun h => lt_asymm h hij
    simp [QS.uT, h1, h2]

lemma haarIntegral_congr_on_det_shell {m : ℕ} (f g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (h : ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → f s = g s) :
    Q.haarIntegralModCenter f = Q.haarIntegralModCenter g := by
  unfold QS.haarIntegralModCenter
  congr 1; funext a
  split_ifs with ha
  · congr 1; funext b
    apply h
    · rw [Matrix.det_mul, det_upperUnitriangular, one_mul]; exact ha.1
    · rw [Matrix.det_mul, det_upperUnitriangular, one_mul]; exact ha.2
  · rfl

lemma haarIntegral_const_mul {n : ℕ} (c : ℂ) (f : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Q.haarIntegralModCenter (fun s => c * f s) = c * Q.haarIntegralModCenter f := by
  unfold QS.haarIntegralModCenter
  rw [← unipotentQuotientIntegral_const_mul₄]
  congr 1; funext a
  split_ifs
  · exact integral_const_mul c _
  · simp

lemma besselValue_iff_of_eq_mul_on_det_shell {m : ℕ} (c : ℂ) (hc : c ≠ 0) (Φ Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (hΦ : ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * Ψ s)
    (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (b : ℂ) : Q.Bv Φ σ₁ σ₂ b ↔ Q.Bv Ψ σ₁ σ₂ (b / c) := by
  have hZ : ∀ W₁ W₂ : Q.x.G (m + 1) → ℂ, Q.haarIntegralModCenter (fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) =
      c * Q.haarIntegralModCenter (fun s => Ψ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) := by
    intro W₁ W₂
    rw [← haarIntegral_const_mul]
    apply haarIntegral_congr_on_det_shell
    intro s h1 h2; rw [hΦ s h1 h2]; ring
  constructor
  · rintro ⟨V₁, hV₁, V₂, hV₂, hV, hb⟩
    refine ⟨fun g => c⁻¹ * V₁ g, const_mul_mem_whittakerModel _ _ _ _ hV₁, V₂, hV₂, ?_, ?_⟩
    · intro W₁ hW₁ W₂ hW₂
      rw [kirillovPairingMeasure_const_mul_left, mul_assoc, hV W₁ hW₁ W₂ hW₂, hZ]
      field_simp
    · rw [← hb]; field_simp
  · rintro ⟨V₁, hV₁, V₂, hV₂, hV, hb⟩
    refine ⟨fun g => c * V₁ g, const_mul_mem_whittakerModel _ _ _ _ hV₁, V₂, hV₂, ?_, ?_⟩
    · intro W₁ hW₁ W₂ hW₂
      rw [kirillovPairingMeasure_const_mul_left, mul_assoc, hV W₁ hW₁ W₂ hW₂, hZ]
    · simp only [mul_assoc, hb]; field_simp
end

lemma q_ge_two {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  have : 2 ≤ Ideal.absNorm w.asIdeal := by omega
  show (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
  exact_mod_cast this

end ArtinGaloisProofs.SplitLocalValueScaling
