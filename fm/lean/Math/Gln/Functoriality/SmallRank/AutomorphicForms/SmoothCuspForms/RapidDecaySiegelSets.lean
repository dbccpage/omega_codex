import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.UnipotentDerivativeBound
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
section
open NumberField MeasureTheory Set Filter Topology Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG aT)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem t_bounds (t : Fin m → ℝ) {c r S : ℝ} (hc : ∀ i j, i ≤ j → -c ≤ t i - t j) (hr : |∑ i, t i| ≤ r)
    (hS0 : 0 ≤ S) (hS : ∀ (b : Fin m) (h : b.val + 1 < m), t b - t ⟨b.val + 1, h⟩ ≤ S) (i : Fin m) :
    -(r / m + (|c| + ((m - 1 : ℕ) : ℝ) * S)) ≤ t i ∧ t i ≤ r / m + (|c| + ((m - 1 : ℕ) : ℝ) * S) := by
  have hm : 0 < m := Fin.pos i
  set W := |c| + ((m - 1 : ℕ) : ℝ) * S
  let T : ℕ → ℝ := fun k => if h : k < m then t ⟨k, h⟩ else 0
  have tele : ∀ k a, a + k < m → T a - T (a + k) ≤ k * S := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a h
      have h1 := ih a (by omega)
      have h2 := hS ⟨a + k, by omega⟩ (by simp; omega)
      simp only [T, dif_pos (show a + k < m by omega), dif_pos h, dif_pos (show a < m by omega)] at h1 ⊢
      simp only [show a + (k + 1) = a + k + 1 by omega] at *
      push_cast
      linarith
  have pair : ∀ i j : Fin m, t i - t j ≤ W := fun i j => by
    rcases le_or_gt i j with h | h
    · have := tele (j.val - i.val) i.val (by omega)
      simp only [T, dif_pos i.2, show i.val + (j.val - i.val) = j.val by omega, dif_pos j.2] at this
      have h3 : ((j.val - i.val : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_right h3 hS0
      have : (0 : ℝ) ≤ |c| := abs_nonneg c
      linarith
    · have := hc j i h.le
      have := le_abs_self c
      have : 0 ≤ ((m - 1 : ℕ) : ℝ) * S := by positivity
      show t i - t j ≤ |c| + ((m - 1 : ℕ) : ℝ) * S
      linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have s1 : (m : ℝ) * t i - ∑ j, t j ≤ m * W := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => pair i j
    simpa [Finset.sum_sub_distrib] using this
  have s2 : ∑ j, t j - m * t i ≤ m * W := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => pair j i
    simpa [Finset.sum_sub_distrib] using this
  have a1 := (abs_le.1 hr).1
  have a2 := (abs_le.1 hr).2
  have e1 : r / m + W = (r + m * W) / m := by field_simp
  constructor
  · rw [e1, neg_div', div_le_iff₀ hm']; linarith
  · rw [e1, le_div_iff₀ hm']; linarith

theorem final_ineq {N : ℕ} {X μ c' B K0 P : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hc' : 0 < c') (hμ : c' * X ≤ μ)
    (hB : 0 ≤ B) (hK : 0 ≤ K0) (hP : P ≤ K0 * B * X ^ N) :
    P ≤ K0 * max 1 (c' ^ N)⁻¹ * B * (min 1 μ) ^ N := by
  suffices key : X ^ N ≤ max 1 (c' ^ N)⁻¹ * (min 1 μ) ^ N by
    refine hP.trans ((mul_le_mul_of_nonneg_left key (by positivity)).trans (le_of_eq (by ring)))
  rcases le_or_gt 1 μ with h | h
  · rw [min_eq_left h, one_pow, mul_one]
    exact (pow_le_one₀ hX0 hX1).trans (le_max_left _ _)
  · rw [min_eq_right h.le]
    have hμ0 : 0 ≤ μ := (mul_nonneg hc'.le hX0).trans hμ
    have : X ^ N ≤ (c' ^ N)⁻¹ * μ ^ N := by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ hX0 (by rw [inv_mul_eq_div, le_div_iff₀ hc']; linarith) N
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG aT pF)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem gap (t : Fin m → ℝ) : ∃ S : ℝ, 0 ≤ S ∧ (∀ (b : Fin m) (h : b.val + 1 < m), t b - t ⟨b.val + 1, h⟩ ≤ S) ∧
    (S = 0 ∨ ∃ (b : Fin m) (h : b.val + 1 < m), t b - t ⟨b.val + 1, h⟩ = S) := by
  classical
  set s := (Finset.univ : Finset (Fin m)).filter fun b => b.val + 1 < m
  rcases s.eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, fun b hb => ?_, .inl rfl⟩
    have : b ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
    rw [h] at this; simp at this
  · let d : Fin m → ℝ := fun b => if hb : b.val + 1 < m then t b - t ⟨b.val + 1, hb⟩ else 0
    obtain ⟨b0, hb0, hmax⟩ := s.exists_max_image d h
    have hb0' := (Finset.mem_filter.1 hb0).2
    refine ⟨max 0 (d b0), le_max_left _ _, fun b hb => ?_, ?_⟩
    · have := hmax b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)
      simp only [d, dif_pos hb] at this
      exact this.trans (le_max_right _ _)
    · rcases le_total (d b0) 0 with h' | h'
      · left; exact max_eq_left h'
      · right; refine ⟨b0, hb0', ?_⟩; rw [max_eq_right h']; simp only [d, dif_pos hb0']

theorem cuspidal_norm_le_on_normOne (hm : 0 < m) (U : Subgroup (GF K m)) (hU : IsOpen (U : Set (GF K m))) (N : ℕ) :
    ∃ (k : ℕ) (C : ℝ), ∀ (φ : G K m → ℂ) (B : ℝ), Cu φ → Sm φ → Fix U φ → RightDerivativesBounded₂ k B φ → ∀ g : G K m, ad g = 1 →
      ‖φ g‖ ≤ C * B * (min 1 (min (dd g) (dd' g))) ^ N := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin m) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin m) (AdeleRingProduct K)))
  have hS : IsCompact S := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  have hCf : IsCompact ((pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) : Set (GF K m)) :=
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd))
  choose Nb hNb0 hNb using fun b : Fin m => lev b U hU hCf
  choose Cb hCb0 hCb using fun b : Fin m => Aop_bd (K := K) b (Nb b) hOm hUT hS
  obtain ⟨cd, hcd0, hcd⟩ := RankinSelbergTheory.C2.normalizedMinimalVector_lower_bound_on_siegel (F := K) hm hUT hS
  set j := (m - 1) * N
  set K0 := 1 + ∑ b : Fin m, (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j
  set c' := cd * Real.exp (-(r / m + |c|))
  have K01 : 1 ≤ K0 := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => by
    have := hCb0 b; positivity)
  refine ⟨j, K0 * max 1 (c' ^ N)⁻¹, fun φ B hφ hs hU' hB g hg => ?_⟩
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, hr, e⟩ := hsg (jG g) hLd
  set g0 := rationalToAdelicGL₄ K _ γ * g
  have eg0 : jG g0 = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have hy : LocalHarmonicAnalysis.Red.dU d * k ∈ S := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have ad0 : ad g0 = 1 := by rw [ad_mul, ad_rat, one_mul, hg]
  rw [show φ g = φ g0 from (hφ.inv γ g).symm, show dd g = dd g0 from (dd_ratG_mul γ g).symm,
    show dd' g = dd' g0 from (dd'_rat γ g).symm]
  have hf : g0.2 ∈ (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) := by
    have : g0.2 = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g0) := rfl
    rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩
  obtain ⟨Sg, hS0, hSle, hSeq⟩ := gap t
  have hB0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hB
  have tb := t_bounds t ht hr hS0 hSle
  obtain ⟨l1, l2⟩ := hcd g0 u hu t _ hy ad0 eg0
  set X := Real.exp (-(((m - 1 : ℕ) : ℝ) * Sg))
  have hX1 : X ≤ 1 := by
    have : 0 ≤ ((m - 1 : ℕ) : ℝ) * Sg := by positivity
    exact Real.exp_le_one_iff.2 (by linarith)
  have hμ : c' * X ≤ min (dd g0) (dd' g0) := by
    have e1 := l1 _ fun i => (tb i).1
    have e2 := l2 _ fun i => (tb i).2
    have : c' * X = cd * Real.exp (-(r / m + (|c| + ((m - 1 : ℕ) : ℝ) * Sg))) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [this]; exact le_min e1 e2
  have hP : ‖φ g0‖ ≤ K0 * B * X ^ N := by
    rcases hSeq with h0 | ⟨b, hb, hbS⟩
    · have : X = 1 := by simp [X, h0]
      rw [this, one_pow, mul_one]
      exact (RankinSelbergTheory.A1.RightDerivativesBounded.norm hB g0).trans (le_mul_of_one_le_left hB0 K01)
    · set b' : Fin m := ⟨b.val + 1, hb⟩
      have h1 := bd_g0 hφ hs hU' le_rfl hB b ⟨b', Fin.lt_def.2 (Nat.lt_succ_self _)⟩ (hNb0 b) g0
        (fun y hy' => hNb b g0.2 hf y hy')
      have h2 := hCb b g0 u hu t _ hy (Sg - 2 * |c|) eg0 fun x z hx hz => by
        have a1 := ht x b hx
        have a2 := ht b' z (Fin.lt_def.1 hz)
        have := le_abs_self c
        linarith
      have ex : Real.exp (-Sg) ^ j = X ^ N := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast [j]; ring
      have hC := hCb0 b
      have h3 : ‖Aop b (Nb b) g0‖ ^ j ≤ (Cb b * Real.exp (2 * |c|)) ^ j * X ^ N := by
        rw [← ex, ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) (h2.trans (le_of_eq ?_)) j
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h4 : (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j ≤ K0 :=
        (Finset.single_le_sum (f := fun b : Fin m => (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j)
          (fun b _ => by have := hCb0 b; positivity) (Finset.mem_univ b)).trans (le_add_of_nonneg_left zero_le_one)
      calc ‖φ g0‖ ≤ (2 * rk K m) ^ j * (B * ‖Aop b (Nb b) g0‖ ^ j) := h1
        _ ≤ (2 * rk K m) ^ j * (B * ((Cb b * Real.exp (2 * |c|)) ^ j * X ^ N)) := by gcongr
        _ = (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j * B * X ^ N := by rw [mul_pow, mul_pow, mul_pow]; ring
        _ ≤ K0 * B * X ^ N := by gcongr
  exact final_ineq (Real.exp_pos _).le hX1 (by positivity) hμ hB0 (by linarith) hP

end RankinSelbergTheory.A2
end
end
