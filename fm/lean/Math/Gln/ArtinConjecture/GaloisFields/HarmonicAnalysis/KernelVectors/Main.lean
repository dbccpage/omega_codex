import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.TruncationBound
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.Equivariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix ArtinGalois.BalanceStatements ArtinGaloisProofs.A6Kern
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section

namespace ArtinGalois.MeanValueTheory

set_option maxHeartbeats 800000 in
theorem kern_holds : ArtinGalois.MeanValueTheory.Kern := by
  intro hKL hKLin M nq ς hς
  obtain ⟨K₀, hK₀⟩ := hKL M ς hς
  set K₁ : ℝ := max |K₀| 1 with hK₁d
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  set N₀ : ℕ := ⌈K₁ ^ (12 / ς)⌉₊ with hN₀d
  refine ⟨K₁ ^ nq N₀, ?_⟩
  intro V _ G _ _ _ _ _ _ _ _ μ _ _ q E hG Y hY
  have hq : ∀ v, 2 ≤ q v := hG.two
  have hloc := fun v (L : ℕ) => hK₀ (G v) (μ v) (q v) (E v) nq (graded_single_factor hG v) L
  choose d e j hdeg horth hspan hsq hU κ hκ hconv hbd using hloc
  have hgb : ∀ v L, IsGradedOrthonormalBasis (μ v) (E v) L (d v L) (e v L) (j v L) := fun v L =>
    ⟨hdeg v L, horth v L, hspan v L, hsq v L, fun k f hf => hG.cont v k f hf⟩
  set η : ℝ := 1 / (2 * ((Fintype.card V : ℝ) + 1)) with hηd
  have hη : 0 < η := by positivity
  obtain ⟨L, hLt⟩ := tail M ς hς η hη
  set L₂ : ℕ := 2 * L + ⌈Y⌉₊ with hL₂
  have hgbL : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v L) (e v L) (j v L) := fun v => hgb v L
  have hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d v L₂) (e v L₂) (j v L₂) := fun v => hgb v L₂
  set S : ℝ := ∏ v, LocalGradedTrace q (fun v => j v L) ς v with hSd
  have hS1 : ∀ v, 1 ≤ LocalGradedTrace q (fun v => j v L) ς v := one_le_Sv hq hgbL hG.zero ς
  have hS : 0 < S := Finset.prod_pos fun v _ => by linarith [hS1 v]
  set σ := Fintype.equivFin (∀ v, Fin (d v L)) with hσ
  set k : (∀ v, G v) → EuclideanSpace ℂ (Fin (Fintype.card (∀ v, Fin (d v L)))) := fun x => WithLp.toLp 2 fun i =>
    ((Real.sqrt (((len q (fun v => j v L) (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) *
      conj (tb (fun v => e v L) (σ.symm i) x) with hkd
  have hk : ∀ x i, k x i = ((Real.sqrt (((len q (fun v => j v L) (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) *
      conj (tb (fun v => e v L) (σ.symm i) x) := fun x i => rfl
  have htc : ∀ α, Continuous (tb (fun v => e v L) α) := continuous_tb (fun v a => (hgbL v).econt a)
  have hsumw : ∑ i, ((len q (fun v => j v L) (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S = 1 := by
    rw [Equiv.sum_comp σ.symm (fun α => ((len q (fun v => j v L) α : ℕ) : ℝ) ^ (-ς) / S), ← Finset.sum_div,
      ← prod_localGradedTrace_eq_sum, div_self hS.ne']
  have hlin := hKLin (∀ v, G v) (Measure.pi μ) (Fintype.card (∀ v, Fin (d v L)))
    (fun i => tb (fun v => e v L) (σ.symm i)) (fun i => ((len q (fun v => j v L) (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S) k
    (fun i => ⟨(htc _).measurable, by
        obtain ⟨C, hC⟩ := (isCompact_range (htc (σ.symm i))).isBounded.exists_norm_le
        exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩, by positivity⟩)
    (fun a b => by
      rw [tb_orthonormal (fun v a b => (hgbL v).orth a b)]
      by_cases h : a = b
      · simp [h]
      · simp [h, σ.symm.injective.ne h])
    (fun x a => rfl) hsumw
  obtain ⟨hlin1, hlin2⟩ := hlin
  refine ⟨Fintype.card (∀ v, Fin (d v L)), k, ?_, ?_, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      continuous_const.mul (Complex.continuous_conj.comp (htc _)))
  · intro x
    rw [EuclideanSpace.norm_eq]
    have h1 : ∀ i, ‖k x i‖ ^ 2 = ((len q (fun v => j v L) (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S *
        ‖tb (fun v => e v L) (σ.symm i) x‖ ^ 2 := by
      intro i
      rw [hk, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
        Complex.norm_conj]
    simp_rw [h1]
    rw [Equiv.sum_comp σ.symm (fun α => ((len q (fun v => j v L) α : ℕ) : ℝ) ^ (-ς) / S *
      ‖tb (fun v => e v L) α x‖ ^ 2)]
    have h2 := wnorm (q := q) hgbL ς x
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h2, div_self hS.ne', Real.sqrt_one]
  · intro a
    exact equiv_part (fun v g => hU v L g) ς S σ k hk a
  · intro I _ 𝒲 _ h𝒲
    have hS₂ : ∑ β, ((len q (fun v => j v L₂) β : ℕ) : ℝ) ^ (-ς) ≤ 2 * S := by
      rw [← prod_localGradedTrace_eq_sum]
      refine s2_le hq hgbL hgb₂ (by omega) M hG.dim hG.zero ς hς η hη.le ?_ (hLt L₂)
      rw [hηd]; field_simp
      have : (0 : ℝ) ≤ Fintype.card V := by positivity
      linarith
    have := trace_part hq hgbL hgb₂ hG.mul hG.cj Y hY (by omega) ς hς S hS hS₂ σ k hk hlin2 I 𝒲 h𝒲
    simpa using this
  · intro T Y₃ h hT1 hY₃ hh horth0
    have hbdd : ∃ b, ∀ x, ‖h x‖ ≤ b := by
      obtain ⟨C, hC⟩ := (isCompact_range hh).isBounded.exists_norm_le
      exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩
    refine (hlin1 T h hT1 hh.measurable hbdd).trans ?_
    have hker : ∀ x x', (‖∑ a, ((Real.sqrt (((len q (fun v => j v L) (σ.symm a) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) *
        conj (tb (fun v => e v L) (σ.symm a) x) * tb (fun v => e v L) (σ.symm a) x'‖ ^ 2 : ℝ) =
        S⁻¹ * ∏ v, ‖κ v L ((x v)⁻¹ * x' v)‖ ^ 2 := by
      intro x x'
      rw [Equiv.sum_comp σ.symm (fun α => ((Real.sqrt (((len q (fun v => j v L) α : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) *
        conj (tb (fun v => e v L) α x) * tb (fun v => e v L) α x')]
      exact ksum ς (fun v => κ v L) (fun v => hκ v L) S hS x x'
    simp_rw [hker, Complex.ofReal_mul]
    set Q := ∫ x, h x * ∫ x', conj (h x') * ((∏ v, ‖κ v L ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ) ∂Measure.pi μ ∂Measure.pi μ with hQd
    have hQ : ∫ x, h x * ∫ x', conj (h x') * (((S⁻¹ : ℝ) : ℂ) * ((∏ v, ‖κ v L ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ))
        ∂Measure.pi μ ∂Measure.pi μ = ((S⁻¹ : ℝ) : ℂ) * Q := by
      have e1 : ∀ x : ∀ v, G v, ∫ x', conj (h x') * (((S⁻¹ : ℝ) : ℂ) * ((∏ v, ‖κ v L ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ)) ∂Measure.pi μ =
          ((S⁻¹ : ℝ) : ℂ) * ∫ x', conj (h x') * ((∏ v, ‖κ v L ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ) ∂Measure.pi μ := by
        intro x; rw [← integral_const_mul]; congr 1; funext x'; ring
      rw [hQd, ← integral_const_mul]; congr 1; funext x; rw [e1]; ring
    rw [hQ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS)]
    set c : ∀ v, Fin (d v L) → ℝ := fun v a => (q v : ℝ) ^ (-(j v L a : ℝ) * ς / 2) with hcd
    set wf : V → ℕ → ℝ := fun v k => (q v : ℝ) ^ (-(k : ℝ) * ς) with hwf
    have hw : ∀ v a, c v a ^ 2 = wf v (j v L a) := by
      intro v a; simp only [hcd, hwf]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    set Λ : V → ℕ → ℝ := fun v m => if m = 0 then LocalGradedTrace q (fun v => j v L) ς v else K₁ * (q v : ℝ) ^ (-(m : ℝ) * ς / 3) with hΛd
    have hΛ0 : ∀ v, Λ v 0 = ∑ a, c v a ^ 2 := by
      intro v; simp only [hΛd, if_true, LocalGradedTrace]; exact Finset.sum_congr rfl fun a _ => (hw v a).symm
    have hbdΛ : ∀ v m, 0 < m → 0 < Λ v m ∧ ∀ h' : G v → ℂ, Continuous h' → (∀ f ∈ E v (m - 1), ∫ x, h' x * f x ∂μ v = 0) →
        ∫ x, ‖∫ x', ((‖κ v L (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * h' x' ∂μ v‖ ^ 2 ∂μ v ≤ Λ v m ^ 2 * ∫ x, ‖h' x‖ ^ 2 ∂μ v := by
      intro v m hm
      have hq0 : (0 : ℝ) < q v := by have := hq v; positivity
      refine ⟨by simp only [hΛd, if_neg hm.ne']; positivity, fun h' hc' ho' => ?_⟩
      have := hbd v L (m - 1) h' hc' ho'
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity))
      simp only [hΛd, if_neg hm.ne']
      have hc : (((m - 1 : ℕ) : ℝ) + 1) = m := by rw [Nat.cast_sub hm]; simp
      rw [hc, mul_pow, mul_pow]
      have hK : K₀ ^ 2 ≤ K₁ ^ 2 := by
        have h1 : |K₀| ≤ K₁ := le_max_left _ _
        nlinarith [abs_nonneg K₀, sq_abs K₀]
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    have hB0 : 0 ≤ S * K₁ ^ nq N₀ * Y₃ ^ (-ς / 4) := by positivity
    have hB : ∀ β : ∀ v, Fin (d v L₂), Y₃ < len q (fun v => j v L₂) β →
        ∏ v, Λ v (j v L₂ (β v)) ≤ S * K₁ ^ nq N₀ * Y₃ ^ (-ς / 4) := by
      intro β hβ
      have h1 := prod_lam q hq K₁ hK₁ ς hς N₀ (nq N₀) (Nat.le_ceil _) (hG.cardFilterLe N₀)
        (fun v => LocalGradedTrace q (fun v => j v L) ς v) hS1 (fun v => j v L₂ (β v))
      refine h1.trans ?_
      have h2 : ((∏ v, q v ^ j v L₂ (β v) : ℕ) : ℝ) ^ (-ς / 4) ≤ Y₃ ^ (-ς / 4) := by
        have := rpow_neg_anti (by linarith : (0 : ℝ) < Y₃) hβ.le (by positivity : (0 : ℝ) ≤ ς / 4)
        simpa [len, neg_div] using this
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hTB := trunc_bound hgbL hgb₂ (by omega) hG.mul hG.cj hG.zero c (fun v a => by positivity) wf hw
      (fun v => κ v L) (fun v => hκ v L) (fun v => hconv v L) Λ hΛ0 hbdΛ h hh Y₃ _ hB0 hB horth0
    calc S⁻¹ * ‖Q‖ ≤ S⁻¹ * (S * K₁ ^ nq N₀ * Y₃ ^ (-ς / 4) * ∫ x, ‖h x‖ ^ 2 ∂Measure.pi μ) :=
          mul_le_mul_of_nonneg_left hTB (by positivity)
      _ = K₁ ^ nq N₀ * Y₃ ^ (-ς / 4) * ∫ x, ‖h x‖ ^ 2 ∂Measure.pi μ := by field_simp

end ArtinGalois.MeanValueTheory
