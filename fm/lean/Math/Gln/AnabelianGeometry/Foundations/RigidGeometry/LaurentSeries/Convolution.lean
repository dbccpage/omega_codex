import Mathlib
noncomputable section
open Filter Topology
namespace PadicSections.G.LtL_L0_A

variable {S : Type} [NormedCommRing S]

def cv (x y : ℤ → S) (n : ℤ) : S := ∑' i, x i * y (n - i)

def e1 (S : Type) [NormedCommRing S] (i : ℤ) : S := if i = 0 then 1 else 0

theorem tendsto_const_sub_atTop_atBot (n : ℤ) : Tendsto (fun i : ℤ => n - i) atTop atBot :=
  tendsto_atTop_atBot.2 fun b => ⟨n - b, fun i hi => by omega⟩

theorem tendsto_convolution_term_cofinite {x y : ℤ → S} {A B : ℝ} (hxA : ∀ i, ‖x i‖ ≤ A) (hyB : ∀ i, ‖y i‖ ≤ B)
    (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0)) (n : ℤ) :
    Tendsto (fun i => x i * y (n - i)) cofinite (𝓝 0) := by
  rw [Int.cofinite_eq]
  refine tendsto_sup.2 ⟨?_, ?_⟩
  · exact hx.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨B, fun i => hyB _⟩)
  · exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨A, fun i => hxA _⟩)
      (hy.comp (tendsto_const_sub_atTop_atBot n))

variable [IsUltrametricDist S]

theorem norm_convolution_le_mul {x y : ℤ → S} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hxA : ∀ i, ‖x i‖ ≤ A)
    (hyB : ∀ i, ‖y i‖ ≤ B) (n : ℤ) : ‖cv x y n‖ ≤ A * B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun i =>
    (norm_mul_le _ _).trans (mul_le_mul (hxA i) (hyB _) (norm_nonneg _) hA)

theorem tendsto_convolution_atBot {x y : ℤ → S} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hxA : ∀ i, ‖x i‖ ≤ A)
    (hyB : ∀ i, ‖y i‖ ≤ B) (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0)) :
    Tendsto (cv x y) atBot (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  set δ := ε / (2 * (A + B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atBot.1 ((NormedAddGroup.tendsto_nhds_zero.1 hx) δ hδ0)
  obtain ⟨N2, hN2⟩ := eventually_atBot.1 ((NormedAddGroup.tendsto_nhds_zero.1 hy) δ hδ0)
  refine eventually_atBot.2 ⟨N1 + N2, fun n hn => ?_⟩
  have key : ∀ i, ‖x i * y (n - i)‖ ≤ δ * (A + B) := by
    intro i
    refine (norm_mul_le _ _).trans ?_
    by_cases hi : i ≤ N1
    · have h1 := (hN1 i hi).le
      calc ‖x i‖ * ‖y (n - i)‖ ≤ δ * B := mul_le_mul h1 (hyB _) (norm_nonneg _) hδ0.le
        _ ≤ δ * (A + B) := by nlinarith
    · have h2 := (hN2 (n - i) (by omega)).le
      calc ‖x i‖ * ‖y (n - i)‖ ≤ A * δ := mul_le_mul (hxA i) h2 (norm_nonneg _) hA
        _ ≤ δ * (A + B) := by nlinarith
  have h3 : ‖cv x y n‖ ≤ δ * (A + B) :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) key
  have h4 : δ * (A + B) < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact h3.trans_lt h4

variable [CompleteSpace S]

theorem summable_convolution_of_bounded_of_tendsto_zero {x y : ℤ → S} {A B : ℝ} (hxA : ∀ i, ‖x i‖ ≤ A) (hyB : ∀ i, ‖y i‖ ≤ B)
    (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0)) (n : ℤ) :
    Summable (fun i => x i * y (n - i)) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_convolution_term_cofinite hxA hyB hx hy n)

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem tendsto_triple_convolution_term_cofinite {x y z : ℤ → S} {M : ℝ} (hM : 0 ≤ M) (hx' : ∀ i, ‖x i‖ ≤ M)
    (hy' : ∀ i, ‖y i‖ ≤ M) (hz' : ∀ i, ‖z i‖ ≤ M) (hx : Tendsto x atBot (𝓝 0))
    (hy : Tendsto y atBot (𝓝 0)) (hz : Tendsto z atBot (𝓝 0)) (n : ℤ) :
    Tendsto (fun p : ℤ × ℤ => x p.1 * y (p.2 - p.1) * z (n - p.2)) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hM1 : 0 < (M + 1) * (M + 1) := by positivity
  set δ := ε / ((M + 1) * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ * ((M + 1) * (M + 1)) = ε := by rw [hδ]; field_simp
  obtain ⟨N1, hN1⟩ := eventually_atBot.1 ((NormedAddGroup.tendsto_nhds_zero.1 hx) δ hδ0)
  obtain ⟨N2, hN2⟩ := eventually_atBot.1 ((NormedAddGroup.tendsto_nhds_zero.1 hy) δ hδ0)
  obtain ⟨N3, hN3⟩ := eventually_atBot.1 ((NormedAddGroup.tendsto_nhds_zero.1 hz) δ hδ0)
  rw [eventually_cofinite]
  refine ((Finset.Icc N1 (n - N2 - N3)) ×ˢ (Finset.Icc (N1 + N2) (n - N3))).finite_toSet.subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq, not_lt] at hp
  have hle : ‖x p.1 * y (p.2 - p.1) * z (n - p.2)‖ ≤ ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have ha := norm_nonneg (x p.1)
  have hb := norm_nonneg (y (p.2 - p.1))
  have hc := norm_nonneg (z (n - p.2))
  have ha' := hx' p.1
  have hb' := hy' (p.2 - p.1)
  have hc' := hz' (n - p.2)
  have a1 : N1 < p.1 := by
    by_contra hcon
    have h0 := hN1 _ (not_lt.1 hcon)
    have : ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖ < ε := by
      rw [← hδε]
      have e1 : ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖ ≤ (M + 1) * (M + 1) := by
        apply mul_le_mul <;> linarith
      calc ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖
          = ‖x p.1‖ * (‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖) := by ring
        _ ≤ ‖x p.1‖ * ((M + 1) * (M + 1)) := mul_le_mul_of_nonneg_left e1 ha
        _ < δ * ((M + 1) * (M + 1)) := mul_lt_mul_of_pos_right h0 hM1
    linarith
  have a2 : N2 < p.2 - p.1 := by
    by_contra hcon
    have h0 := hN2 _ (not_lt.1 hcon)
    have : ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖ < ε := by
      rw [← hδε]
      have e1 : ‖x p.1‖ * ‖z (n - p.2)‖ ≤ (M + 1) * (M + 1) := by
        apply mul_le_mul <;> linarith
      calc ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖
          = ‖y (p.2 - p.1)‖ * (‖x p.1‖ * ‖z (n - p.2)‖) := by ring
        _ ≤ ‖y (p.2 - p.1)‖ * ((M + 1) * (M + 1)) := mul_le_mul_of_nonneg_left e1 hb
        _ < δ * ((M + 1) * (M + 1)) := mul_lt_mul_of_pos_right h0 hM1
    linarith
  have a3 : N3 < n - p.2 := by
    by_contra hcon
    have h0 := hN3 _ (not_lt.1 hcon)
    have : ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖ < ε := by
      rw [← hδε]
      have e1 : ‖x p.1‖ * ‖y (p.2 - p.1)‖ ≤ (M + 1) * (M + 1) := by
        apply mul_le_mul <;> linarith
      calc ‖x p.1‖ * ‖y (p.2 - p.1)‖ * ‖z (n - p.2)‖
          = ‖z (n - p.2)‖ * (‖x p.1‖ * ‖y (p.2 - p.1)‖) := by ring
        _ ≤ ‖z (n - p.2)‖ * ((M + 1) * (M + 1)) := mul_le_mul_of_nonneg_left e1 hc
        _ < δ * ((M + 1) * (M + 1)) := mul_lt_mul_of_pos_right h0 hM1
    linarith
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  omega

theorem laurentConvolution_assoc {x y z : ℤ → S} {M : ℝ} (hM : 0 ≤ M) (hx' : ∀ i, ‖x i‖ ≤ M)
    (hy' : ∀ i, ‖y i‖ ≤ M) (hz' : ∀ i, ‖z i‖ ≤ M) (hx : Tendsto x atBot (𝓝 0))
    (hy : Tendsto y atBot (𝓝 0)) (hz : Tendsto z atBot (𝓝 0)) (n : ℤ) :
    cv (cv x y) z n = cv x (cv y z) n := by
  have hT := tendsto_triple_convolution_term_cofinite hM hx' hy' hz' hx hy hz n
  have hsum : Summable (fun p : ℤ × ℤ => x p.1 * y (p.2 - p.1) * z (n - p.2)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hT
  have h1 : ∀ k : ℤ, Summable (fun i => x i * y (k - i) * z (n - k)) := fun k =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (hT.comp (Function.Injective.tendsto_cofinite (f := fun i : ℤ => (i, k))
        (fun a b e => by simpa using e)))
  have h2 : ∀ i : ℤ, Summable (fun k => x i * y (k - i) * z (n - k)) := fun i =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (hT.comp (Function.Injective.tendsto_cofinite (f := fun k : ℤ => (i, k))
        (fun a b e => by simpa using e)))
  have eL : cv (cv x y) z n = ∑' k, ∑' i, x i * y (k - i) * z (n - k) := by
    unfold cv
    congr 1; ext k
    exact ((summable_convolution_of_bounded_of_tendsto_zero hx' hy' hx hy k).tsum_mul_right _).symm
  have eR : cv x (cv y z) n = ∑' i, ∑' k, x i * y (k - i) * z (n - k) := by
    unfold cv
    congr 1; ext i
    rw [← (summable_convolution_of_bounded_of_tendsto_zero hy' hz' hy hz (n - i)).tsum_mul_left,
      ← (Equiv.subRight i).tsum_eq (fun m => x i * (y m * z (n - i - m)))]
    congr 1; ext k
    simp only [Equiv.subRight_apply]
    rw [show n - i - (k - i) = n - k by ring]; ring
  rw [eL, eR]
  exact Summable.tsum_comm' (f := fun i k => x i * y (k - i) * z (n - k)) hsum h2 h1

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem laurentConvolution_comm (x y : ℤ → S) (n : ℤ) : cv x y n = cv y x n := by
  unfold cv
  rw [← (Equiv.subLeft n).tsum_eq (fun i => y i * x (n - i))]
  congr 1; ext i
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

theorem laurentConvolution_add {x y y' : ℤ → S} {A B : ℝ} (hxA : ∀ i, ‖x i‖ ≤ A) (hyB : ∀ i, ‖y i‖ ≤ B)
    (hyB' : ∀ i, ‖y' i‖ ≤ B) (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0))
    (hy' : Tendsto y' atBot (𝓝 0)) (n : ℤ) :
    cv x (fun i => y i + y' i) n = cv x y n + cv x y' n := by
  unfold cv
  simp only [mul_add]
  exact (summable_convolution_of_bounded_of_tendsto_zero hxA hyB hx hy n).tsum_add (summable_convolution_of_bounded_of_tendsto_zero hxA hyB' hx hy' n)

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem one_laurentConvolution (y : ℤ → S) (n : ℤ) : cv (e1 S) y n = y n := by
  unfold cv
  rw [tsum_eq_single 0 (fun b hb => by simp [e1, hb])]
  simp [e1]
