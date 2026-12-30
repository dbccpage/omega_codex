import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.DiscExpansion
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LogDeterminantBound
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.DriftByCompactness
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GramVolume
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GainTransfer

open Complex Matrix
open scoped NumberField Real

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {d : ℕ}

theorem gain_of_symplectic_lie_element (g d : ℕ) : ∃ (r₀ C : ℝ), 0 < r₀ ∧ ∀ (e : Fin d → Mat ℝ (g + g)) (X) (r : ℝ),
    Orth e → X ∈ lin e → IsInSymplecticLieAlgebra X → nm X ≤ 1 → 0 ≤ r → r ≤ r₀ →
    Gain e 1 r (r ^ 2 / 2 * (AdjointOffFrameNormSq e (sym X) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym X)) - C * r ^ 3) := by
  obtain ⟨r₁, C₁, hr₁, hD⟩ := disc_expansion g
  obtain ⟨r₂, C₂, hr₂, hU⟩ := le_logGramDet_second_order (g + g) d (1 + nm (StandardAlternatingMatrix₂ ℝ g) + 2 * |C₁| + |C₁|)
  refine ⟨min (min r₁ r₂) 1, C₂, lt_min (lt_min hr₁ hr₂) one_pos, ?_⟩
  intro e X r he hXe hX hXn hr0 hrr
  have hr1 : r ≤ r₁ := le_trans hrr (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr2 : r ≤ r₂ := le_trans hrr (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr3 : r ≤ 1 := le_trans hrr (min_le_right _ _)
  obtain ⟨A, B, hA, hB, hAn, hBn, hAB⟩ := hD X hX hXn
  have hC₁ : 0 ≤ |C₁| := abs_nonneg _
  have hEs : 0 ≤ nm (StandardAlternatingMatrix₂ ℝ g) := matrixNorm_nonneg₅ _
  let G : ℂ → ℝ := fun w => CGain_L e (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B w) +
    AdjointOffFrameNormSq e (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B w) - C₂ * r ^ 3
  have hGc : Continuous G := by
    have hW := CGain_cont_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B
    exact (((CGain_cont_L e).comp hW).add ((continuous_frameQuadraticForm e).comp hW)).sub continuous_const
  let f : ℝ → ℝ := fun t => G (circleMap 0 r t)
  have hfc : Continuous f := hGc.comp (continuous_circleMap 0 r)
  unfold Gain
  refine ⟨X, hXe, by simpa using hXn, f, hfc, ?_, ?_⟩
  ·
    have hper : Function.Periodic f (2 * π) := fun t => by
      show G (circleMap 0 r (t + 2 * π)) = G (circleMap 0 r t)
      rw [periodic_circleMap 0 r t]
    have hshift : ∀ u, ∫ t in (0 : ℝ)..2 * π, f (t + u) = ∫ t in (0 : ℝ)..2 * π, f t := by
      intro u
      rw [intervalIntegral.integral_comp_add_right f u, zero_add, add_comm (2 * π) u,
        hper.intervalIntegral_add_eq u 0, zero_add]
    have hpt : ∀ t, 2 * r ^ 2 * (AdjointOffFrameNormSq e (sym X) + AdjointOffFrameNormSq e (StandardAlternatingMatrix₂ ℝ g * sym X)) - 4 * (C₂ * r ^ 3) ≤
        f t + f (t + π / 2) + f (t + (π / 2 + π / 2)) + f (t + (π / 2 + π / 2 + π / 2)) := by
      intro t
      have e1 : f (t + π / 2) = G (I * circleMap 0 r t) := by
        show G (circleMap 0 r (t + π / 2)) = _
        rw [CGain_circle]
      have e2 : f (t + (π / 2 + π / 2)) = G (I * (I * circleMap 0 r t)) := by
        show G (circleMap 0 r (t + (π / 2 + π / 2))) = _
        rw [← add_assoc, CGain_circle, CGain_circle]
      have e3 : f (t + (π / 2 + π / 2 + π / 2)) = G (I * (I * (I * circleMap 0 r t))) := by
        show G (circleMap 0 r (t + (π / 2 + π / 2 + π / 2))) = _
        rw [← add_assoc, ← add_assoc, CGain_circle, CGain_circle, CGain_circle]
      rw [e1, e2, e3]
      have hL := CGain_sum_L e (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t)
      have hQ := sum_frameQuadraticForm_quarter_turns e (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t)
      have hn := quadraticForm_nonneg_of_orthonormal he ((circleMap 0 r t ^ 2).re • A + (circleMap 0 r t ^ 2).im • B)
      have hre : (circleMap 0 r t).re ^ 2 + (circleMap 0 r t).im ^ 2 = r ^ 2 := by
        rw [circleMap_zero_re, circleMap_zero_im, mul_pow, mul_pow, ← mul_add,
          Real.cos_sq_add_sin_sq, mul_one]
      rw [hre] at hQ
      simp only [G, f]
      linarith
    have hint : ∀ u, IntervalIntegrable (fun t => f (t + u)) MeasureTheory.volume 0 (2 * π) :=
      fun u => (by fun_prop : Continuous fun t => f (t + u)).intervalIntegrable _ _
    have hsum : ∫ t in (0 : ℝ)..2 * π, (f t + f (t + π / 2) + f (t + (π / 2 + π / 2)) +
        f (t + (π / 2 + π / 2 + π / 2))) = 4 * ∫ t in (0 : ℝ)..2 * π, f t := by
      rw [intervalIntegral.integral_add (((hfc.intervalIntegrable 0 (2 * π)).add (hint _)).add
          (hint _)) (hint _),
        intervalIntegral.integral_add ((hfc.intervalIntegrable 0 (2 * π)).add (hint _)) (hint _),
        intervalIntegral.integral_add (hfc.intervalIntegrable 0 (2 * π)) (hint _),
        hshift, hshift, hshift]
      ring
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
      (continuous_const.intervalIntegrable 0 (2 * π))
      ((((hfc.intervalIntegrable 0 (2 * π)).add (hint _)).add (hint _)).add (hint _))
      (fun t _ => hpt t)
    rw [hsum, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  ·
    intro t s hs hsim
    have hcx1 : cx (1 : Mat ℝ (g + g)) = 1 := by
      unfold cx; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [hcx1, Matrix.one_mul] at hsim
    have hz : ‖circleMap 0 r t‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr0]
    obtain ⟨h1, h2⟩ := hAB (circleMap 0 r t) s (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t))
      (by rw [hz]; exact hr1) hs hsim rfl
    rw [hz] at h1 h2
    have hK : C₁ * r ^ 3 ≤ (1 + nm (StandardAlternatingMatrix₂ ℝ g) + 2 * |C₁| + |C₁|) * r ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁]) (pow_nonneg hr0 3)
    have hsymT : (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t))ᵀ =
        CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t) := by
      simp only [CGain_W, Matrix.transpose_add, Matrix.transpose_smul, CGain_sym_t,
        transpose_symplecticForm_mul_sym hX, hA, hB]
    have hWn : nm (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t)) ≤
        (1 + nm (StandardAlternatingMatrix₂ ℝ g) + 2 * |C₁| + |C₁|) * r := by
      set z := circleMap 0 r t
      have a1 := nm_add (z.re • sym X + z.im • (StandardAlternatingMatrix₂ ℝ g * sym X) + (z ^ 2).re • A) ((z ^ 2).im • B)
      have a2 := nm_add (z.re • sym X + z.im • (StandardAlternatingMatrix₂ ℝ g * sym X)) ((z ^ 2).re • A)
      have a3 := nm_add (z.re • sym X) (z.im • (StandardAlternatingMatrix₂ ℝ g * sym X))
      have s1 := nm_smul z.re (sym X)
      have s2 := nm_smul z.im (StandardAlternatingMatrix₂ ℝ g * sym X)
      have s3 := nm_smul (z ^ 2).re A
      have s4 := nm_smul (z ^ 2).im B
      have hP : nm (sym X) ≤ 1 := (matrixNorm_sym_le X).trans hXn
      have hQ : nm (StandardAlternatingMatrix₂ ℝ g * sym X) ≤ nm (StandardAlternatingMatrix₂ ℝ g) :=
        (matrixNorm_mul_le₄ _ _).trans (by simpa using mul_le_mul_of_nonneg_left hP hEs)
      have b1 : ‖z.re‖ ≤ r := by rw [Real.norm_eq_abs, ← hz]; exact abs_re_le_norm z
      have b2 : ‖z.im‖ ≤ r := by rw [Real.norm_eq_abs, ← hz]; exact abs_im_le_norm z
      have hz2 : ‖z ^ 2‖ ≤ r := by
        rw [norm_pow, hz]; nlinarith
      have b3 : ‖(z ^ 2).re‖ ≤ r := by rw [Real.norm_eq_abs]; exact (abs_re_le_norm _).trans hz2
      have b4 : ‖(z ^ 2).im‖ ≤ r := by rw [Real.norm_eq_abs]; exact (abs_im_le_norm _).trans hz2
      have p1 : ‖z.re‖ * nm (sym X) ≤ r * 1 := mul_le_mul b1 hP (matrixNorm_nonneg₅ _) hr0
      have p2 : ‖z.im‖ * nm (StandardAlternatingMatrix₂ ℝ g * sym X) ≤ r * nm (StandardAlternatingMatrix₂ ℝ g) := mul_le_mul b2 hQ (matrixNorm_nonneg₅ _) hr0
      have p3 : ‖(z ^ 2).re‖ * nm A ≤ r * |C₁| :=
        mul_le_mul b3 (hAn.trans (le_abs_self _)) (matrixNorm_nonneg₅ _) hr0
      have p4 : ‖(z ^ 2).im‖ * nm B ≤ r * |C₁| :=
        mul_le_mul b4 (hBn.trans (le_abs_self _)) (matrixNorm_nonneg₅ _) hr0
      have : nm (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B z) ≤ r + r * nm (StandardAlternatingMatrix₂ ℝ g) + 2 * (r * |C₁|) := by
        unfold CGain_W; linarith
      nlinarith
    have hu := hU e s (CGain_W (sym X) (StandardAlternatingMatrix₂ ℝ g * sym X) A B (circleMap 0 r t)) r he hs.isUnit hsymT
      hr0 hr2 hWn (h1.trans hK) (h2.trans hK)
    rw [logGramDet_one_of_orthonormal he, zero_add]
    exact hu

theorem exists_gain {b : Fin d → Mat ℝ (g + g)} (h : LinearIndependent ℝ b) (ha : SubAlg (lin b))
    {k₀ : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k₀)
    (hn : ¬ ((∀ X ∈ lin b, k₀⁻¹ * (k₀ * X * k₀⁻¹)ᵀ * k₀ ∈ lin b) ∧ Nrm (lin b) (FrameComplexStructure₅ k₀)))
    {r₀ : ℝ} (hr : 0 < r₀) : ∃ r₁ r₂ c₀ c₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < r₂ ∧ r₂ ≤ r₀ ∧ 0 < c₀ ∧ 0 < c₁ ∧
      Gain b k₀ r₁ (2 * c₀) ∧ ∀ k, IsSymplecticMatrix k → uu b k₀ + c₀ ≤ uu b k → Gain b k r₂ c₁ := by
  obtain ⟨ρ, C, hρ, hG⟩ := gain_of_symplectic_lie_element g d
  obtain ⟨e₀, A₀, he₀, -, -, hmem0, hmul0, hgram0⟩ := exists_orth h hk.isUnit
  have hL0 : SubAlg (lin e₀) := CGain_subAlg hk hmem0 ha
  have hd : IsUnit k₀.det := (Matrix.isUnit_iff_isUnit_det k₀).mp hk.isUnit
  have hkk : k₀ * k₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have c1 : ∀ M : Mat ℝ (g + g), k₀ * (k₀⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hkk, Matrix.one_mul]
  have hback : ∀ Y : Mat ℝ (g + g), k₀ * (k₀⁻¹ * Y * k₀) * k₀⁻¹ = Y := fun Y => by
    simp only [Matrix.mul_assoc, c1, hkk, Matrix.mul_one]
  have hL1 : ∀ X ∈ lin e₀, IsInSymplecticLieAlgebra X := by obtain ⟨h1, -⟩ := hL0; exact h1
  have hpos : ∃ X ∈ lin e₀, IsInSymplecticLieAlgebra X ∧ nm X ≤ 1 ∧ 0 < AdjointOffFrameNormSq e₀ (sym X) + AdjointOffFrameNormSq e₀ (StandardAlternatingMatrix₂ ℝ g * sym X) := by
    by_contra hcon
    push_neg at hcon
    have hparts : ∀ X ∈ lin e₀, Nrm (lin e₀) (sym X) ∧ Nrm (lin e₀) (StandardAlternatingMatrix₂ ℝ g * sym X) := by
      intro X hX
      have hnX := matrixNorm_nonneg₅ X
      have hne : nm X + 1 ≠ 0 := ne_of_gt (by linarith)
      set t : ℝ := 1 / (nm X + 1) with ht
      have ht0 : 0 < t := by rw [ht]; exact one_div_pos.mpr (by linarith)
      have htt : t * (nm X + 1) = 1 := by rw [ht]; exact div_mul_cancel₀ 1 hne
      have hXt : t • X ∈ lin e₀ := Submodule.smul_mem _ t hX
      have hnt : nm (t • X) ≤ 1 := by
        have := nm_smul t X
        rw [Real.norm_eq_abs, abs_of_pos ht0] at this
        linarith
      have hsym : sym (t • X) = t • sym X := by
        unfold sym; rw [Matrix.transpose_smul]; module
      have hle := hcon (t • X) hXt (hL1 _ hXt) hnt
      rw [hsym, Matrix.mul_smul, frameQuadraticForm_smul, frameQuadraticForm_smul] at hle
      have q1 := quadraticForm_nonneg_of_orthonormal he₀ (sym X)
      have q2 := quadraticForm_nonneg_of_orthonormal he₀ (StandardAlternatingMatrix₂ ℝ g * sym X)
      have ht2 : 0 < t ^ 2 := by positivity
      have hs0 : AdjointOffFrameNormSq e₀ (sym X) + AdjointOffFrameNormSq e₀ (StandardAlternatingMatrix₂ ℝ g * sym X) ≤ 0 := by
        by_contra hh; push_neg at hh; nlinarith
      exact ⟨(quadraticForm_eq_zero_iff_normalises he₀).mp (by linarith), (quadraticForm_eq_zero_iff_normalises he₀).mp (by linarith)⟩
    obtain ⟨hT, hE⟩ := normalises_of_parts hL0 hparts
    apply hn
    refine ⟨fun X hX => ?_, ?_⟩
    · have h1 : k₀ * X * k₀⁻¹ ∈ lin e₀ := (hmem0 X).mpr hX
      have h2 := hT _ h1
      exact (hmem0 _).mp (by rw [hback]; exact h2)
    · intro X hX
      have h1 : k₀ * X * k₀⁻¹ ∈ lin e₀ := (hmem0 X).mpr hX
      have h2 := hE _ h1
      apply (hmem0 _).mp
      have heq : k₀ * (FrameComplexStructure₅ k₀ * X - X * FrameComplexStructure₅ k₀) * k₀⁻¹ =
          StandardAlternatingMatrix₂ ℝ g * (k₀ * X * k₀⁻¹) - k₀ * X * k₀⁻¹ * StandardAlternatingMatrix₂ ℝ g := by
        simp only [FrameComplexStructure₅, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, c1, hkk, Matrix.mul_one]
      rw [heq]; exact h2
  obtain ⟨X₀, hX₀, hX₀s, hX₀n, hq₀⟩ := hpos
  have hC1 : 0 < 4 * (|C| + 1) := by positivity
  set q₀ := AdjointOffFrameNormSq e₀ (sym X₀) + AdjointOffFrameNormSq e₀ (StandardAlternatingMatrix₂ ℝ g * sym X₀) with hq₀def
  set r₁ := min (min r₀ ρ) (q₀ / (4 * (|C| + 1))) with hr₁
  have hr₁pos : 0 < r₁ := lt_min (lt_min hr hρ) (div_pos hq₀ hC1)
  have hr₁a : r₁ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁b : r₁ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁c : r₁ * (4 * (|C| + 1)) ≤ q₀ := (le_div_iff₀ hC1).mp (min_le_right _ _)
  have hCr : C * r₁ ^ 3 ≤ r₁ ^ 2 * q₀ / 4 := by
    have h1 : C * r₁ ≤ q₀ / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hr₁pos.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r₁)]
  have hG0 := hG e₀ X₀ r₁ he₀ hX₀ hX₀s hX₀n hr₁pos.le hr₁b
  set c₀ := r₁ ^ 2 * q₀ / 8 with hc₀def
  have hc₀ : 0 < c₀ := div_pos (mul_pos (pow_pos hr₁pos 2) hq₀) (by norm_num)
  have hnear : Gain b k₀ r₁ (2 * c₀) :=
    CGain_transfer hk hmem0 hmul0 (CGain_mono hG0 (by rw [← hq₀def]; linarith))
  have ha1 : Real.exp (-(2 * c₀)) < 1 := (Real.exp_lt_exp.mpr (by linarith : -(2 * c₀) < 0)).trans_eq Real.exp_zero
  obtain ⟨c, hc, hdrift⟩ := exists_drift g d ha1
  set r₂ := min (min r₀ ρ) (c / (4 * (|C| + 1))) with hr₂
  have hr₂pos : 0 < r₂ := lt_min (lt_min hr hρ) (div_pos hc hC1)
  have hr₂a : r₂ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂b : r₂ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂c : r₂ * (4 * (|C| + 1)) ≤ c := (le_div_iff₀ hC1).mp (min_le_right _ _)
  have hCr2 : C * r₂ ^ 3 ≤ r₂ ^ 2 * c / 4 := by
    have h1 : C * r₂ ≤ c / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hr₂pos.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r₂)]
  set c₁ := r₂ ^ 2 * c / 4 with hc₁def
  have hc₁ : 0 < c₁ := div_pos (mul_pos (pow_pos hr₂pos 2) hc) (by norm_num)
  refine ⟨r₁, r₂, c₀, c₁, hr₁pos, hr₁a, hr₂pos, hr₂a, hc₀, hc₁, hnear, ?_⟩
  intro k hk' hku
  obtain ⟨e, A, he, -, -, hmem, hmul, hgram⟩ := exists_orth h hk'.isUnit
  have hLe : SubAlg (lin e) := CGain_subAlg hk' hmem ha
  have hdet : |(of fun i j => (e i * e j).trace).det| ≤ Real.exp (-(2 * c₀)) := by
    have h0 := abs_det_trace_le he₀
    have hp := Real.exp_pos (2 * uu b k)
    have h1 : Real.exp (2 * uu b k) * |(of fun i j => (e i * e j).trace).det| ≤
        Real.exp (2 * uu b k₀) := by
      rw [← hgram, hgram0]
      exact mul_le_of_le_one_right (Real.exp_pos _).le h0
    have h2 : Real.exp (2 * uu b k₀) ≤ Real.exp (2 * uu b k) * Real.exp (-(2 * c₀)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact le_of_mul_le_mul_left (h1.trans h2) hp
  obtain ⟨X, hX, hXn, hXq⟩ := hdrift e he hLe hdet
  have hXs : IsInSymplecticLieAlgebra X := by obtain ⟨h1, -⟩ := hLe; exact h1 X hX
  have hGk := hG e X r₂ he hX hXs hXn hr₂pos.le hr₂b
  refine CGain_transfer hk' hmem hmul (CGain_mono hGk ?_)
  nlinarith [mul_le_mul_of_nonneg_left hXq (sq_nonneg r₂)]

end MumfordTateTateForms
