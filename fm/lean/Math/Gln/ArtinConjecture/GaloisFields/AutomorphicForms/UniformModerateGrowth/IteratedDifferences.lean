import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.TelescopingBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem region0 {N : Set (ComplexGLProduct W r)} (hN : N ∈ 𝓝 (1 : ComplexGLProduct W r)) : ∃ η > 0, ∀ τ : W × I0 r → ℝ, ‖τ‖ < η → OneParameterProduct₃ (AllDirections W r) τ ∈ N := by
  have := (continuous_oneParameterProduct (AllDirections W r)).continuousAt (x := 0)
  rw [ContinuousAt, oneParameterProduct_zero] at this
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 (this.eventually hN)
  exact ⟨η, hη, fun τ hτ => H (by rwa [dist_zero_right])⟩

theorem step (n : ℕ) {N : Set (ComplexGLProduct W r)} (hN : N ∈ 𝓝 (1 : ComplexGLProduct W r)) : ∃ C ε1 : ℝ, 0 ≤ C ∧ 0 < ε1 ∧
    ∀ H : ComplexGLProduct W r → ℂ, IsSmoothAlongBasis H → ∀ (z y : ComplexGLProduct W r) (ε M : ℝ), 0 ≤ ε → ε ≤ ε1 → IsNearOne ε y →
      (∀ l : List (W × I0 r), l.length ≤ n + 1 → ∀ c ∈ N, ‖iteratedBasisDeriv l H (z * c)‖ ≤ M) →
      ∀ l : List (W × I0 r), l.length ≤ n → ‖iteratedBasisDeriv l (fun c => H (c * y) - H c) z‖ ≤ C * ε * M := by
  obtain ⟨δ, hδ, hψ⟩ := psi_bd r
  obtain ⟨η, hη, hreg⟩ := region hN
  obtain ⟨η0, hη0, hreg0⟩ := region0 hN
  set K : ℝ := Fintype.card (I0 r) * (2 * r ^ 3 + r ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set nL : ℝ := ((AllDirections W r).length : ℝ) with hnL
  refine ⟨K * n * (1 + K) ^ n + nL * (2 * r), min 1 (min (δ / (r + 1)) (min η η0 / (2 * r + 1))), by positivity,
    lt_min one_pos (lt_min (by positivity) (by have := lt_min hη hη0; positivity)), ?_⟩
  intro H hH z y ε M hε hε1 hy hM l hl
  have hε1' : ε ≤ 1 := hε1.trans (min_le_left _ _)
  have hεδ : ε ≤ δ / (r + 1) := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεη : ε ≤ min η η0 / (2 * r + 1) := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM [] (by simp) 1 (mem_of_mem_nhds hN))
  have hyw : ∀ w, ‖((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) - 1‖ ≤ r * ε := fun w =>
    op_le _ ε hε fun i j => (hy w i j).1
  have hrε : r * ε < δ := by
    have : r * ε ≤ r * (δ / (r + 1)) := mul_le_mul_of_nonneg_left hεδ hr
    have h2 : r * (δ / (r + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hψy : ∀ w, PhL (lI r) (psi r ((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) = y w ∧
      ‖psi r ((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 2 * (r * ε) := fun w => by
    obtain ⟨h1, h2⟩ := hψ _ (lt_of_le_of_lt (hyw w) hrε)
    exact ⟨h1, h2.trans (by linarith [hyw w])⟩
  have hτ : ‖oneParameterCoordinates y‖ ≤ 2 * (r * ε) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
    (norm_le_pi_norm _ a.2).trans (hψy a.1).2
  have h2rε : 2 * (r * ε) < min η η0 := by
    have : 2 * (r * ε) ≤ 2 * r * (min η η0 / (2 * r + 1)) := by nlinarith
    have h2 : 2 * r * (min η η0 / (2 * r + 1)) < min η η0 := by
      have := lt_min hη hη0
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hτη : ‖oneParameterCoordinates y‖ < η := lt_of_le_of_lt hτ (lt_of_lt_of_le h2rε (min_le_left _ _))
  have hfac : OneParameterProduct₃ (AllDirections W r) (oneParameterCoordinates y) = y := fac y fun w => (hψy w).1
  have hyN : y ∈ N := hfac ▸ hreg0 _ (lt_of_le_of_lt hτ (lt_of_lt_of_le h2rε (min_le_right _ _)))
  rw [derl_sub_of_aSmo _ _ (aSmo_comp_mul_right hH y) hH l]
  show ‖iteratedBasisDeriv l (fun c => H (c * y)) z - iteratedBasisDeriv l H z‖ ≤ _
  have e : iteratedBasisDeriv l (fun c => H (c * y)) z - iteratedBasisDeriv l H z =
      (iteratedBasisDeriv l (fun c => H (c * y)) z - iteratedBasisDeriv l H (z * y)) + (iteratedBasisDeriv l H (z * y) - iteratedBasisDeriv l H z) := by ring
  rw [e]
  have b1 : ‖iteratedBasisDeriv l (fun c => H (c * y)) z - iteratedBasisDeriv l H (z * y)‖ ≤ K * ε * l.length * (1 + K * ε) ^ l.length * M :=
    norm_iteratedBasisDeriv_rightTranslate_sub_le (K * ε) (by positivity) (fun a => by
      have := ad_bd ε hε hε1' y hy a; rw [hK]; linarith) l.length l rfl H hH z M
      (fun v hv => hM v (by omega) y hyN)
  have b1' : K * ε * l.length * (1 + K * ε) ^ l.length * M ≤ K * n * (1 + K) ^ n * ε * M := by
    have h1 : (1 + K * ε) ^ l.length ≤ (1 + K) ^ n := by
      calc (1 + K * ε) ^ l.length ≤ (1 + K) ^ l.length :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) _
        _ ≤ (1 + K) ^ n := pow_le_pow_right₀ (by linarith) hl
    have h2 : (l.length : ℝ) ≤ n := by exact_mod_cast hl
    have h3 : 0 ≤ K * ε := by positivity
    calc K * ε * l.length * (1 + K * ε) ^ l.length * M ≤ K * ε * n * (1 + K) ^ n * M := by gcongr
      _ = _ := by ring
  have hC1 : C1 (iteratedBasisDeriv l H) := ⟨(hH l).2, fun a => (hH (a :: l)).1⟩
  have b2 : ‖iteratedBasisDeriv l H (z * OneParameterProduct₃ (AllDirections W r) (oneParameterCoordinates y)) - iteratedBasisDeriv l H z‖ ≤
      M * ((AllDirections W r).map fun b => |oneParameterCoordinates y b|).sum :=
    norm_sub_le_telescoping_sum hC1 z (oneParameterCoordinates y) M (AllDirections W r) (fun b L' hb s hs => by
      have hL' : L' ∈ (AllDirections W r).tails := by
        rw [List.mem_tails] at hb ⊢
        exact (List.suffix_cons b L').trans hb
      have hs' : |s| < η := lt_of_le_of_lt ((abs_le_of_uIcc hs).trans
        (by simpa using norm_le_pi_norm (oneParameterCoordinates y) b)) hτη
      have := hM (b :: l) (by simp; omega) _ (hreg L' hL' b (oneParameterCoordinates y) s hτη hs')
      rwa [← mul_assoc] at this)
  rw [hfac] at b2
  have hsum : ((AllDirections W r).map fun b => |oneParameterCoordinates y b|).sum ≤ nL * (2 * (r * ε)) := by
    have := List.sum_le_card_nsmul ((AllDirections W r).map fun b => |oneParameterCoordinates y b|) (2 * (r * ε)) (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨b, -, rfl⟩ := hx
      exact (by simpa using norm_le_pi_norm (oneParameterCoordinates y) b : |oneParameterCoordinates y b| ≤ ‖oneParameterCoordinates y‖).trans hτ)
    simpa [nL] using this
  calc _ ≤ K * ε * l.length * (1 + K * ε) ^ l.length * M + M * ((AllDirections W r).map fun b => |oneParameterCoordinates y b|).sum :=
        norm_add_le_of_le b1 b2
    _ ≤ K * n * (1 + K) ^ n * ε * M + M * (nL * (2 * (r * ε))) :=
        add_le_add b1' (mul_le_mul_of_nonneg_left hsum hM0)
    _ = _ := by ring

theorem core (J : ℕ) : ∀ {N : Set (ComplexGLProduct W r)}, N ∈ 𝓝 (1 : ComplexGLProduct W r) → ∃ C ε0 : ℝ, 0 ≤ C ∧ 0 < ε0 ∧
    ∀ H : ComplexGLProduct W r → ℂ, IsSmoothAlongBasis H → ∀ (x : ComplexGLProduct W r) (M ε : ℝ) (ys : List (ComplexGLProduct W r)), 0 ≤ ε → ε ≤ ε0 →
      ys.length = J → (∀ y ∈ ys, IsNearOne ε y) →
      (∀ l : List (W × I0 r), l.length ≤ J → ∀ c ∈ N, ‖iteratedBasisDeriv l H (x * c)‖ ≤ M) →
      ‖EisensteinContinuation.K.IteratedDifference₅ (ys.map fun y u => u * y) H x‖ ≤ C * ε ^ J * M := by
  induction J with
  | zero =>
    intro N hN
    refine ⟨1, 1, zero_le_one, one_pos, fun H hH x M ε ys hε hε0 hys hy hM => ?_⟩
    rw [List.length_eq_zero_iff] at hys
    subst hys
    have := hM [] (by simp) 1 (mem_of_mem_nhds hN)
    simpa [EisensteinContinuation.K.IteratedDifference₅, iteratedBasisDeriv] using this
  | succ J ih =>
    intro N hN
    obtain ⟨V, hVo, hV1, hVV⟩ := exists_open_nhds_one_mul_subset hN
    have hV : V ∈ 𝓝 (1 : ComplexGLProduct W r) := hVo.mem_nhds hV1
    obtain ⟨C1, ε1, hC1, hε1, hstep⟩ := step J hV
    obtain ⟨C0, ε0, hC0, hε0, hcore⟩ := ih hV
    refine ⟨C0 * C1, min ε0 ε1, by positivity, lt_min hε0 hε1, fun H hH x M ε ys hε hεm hys hy hM => ?_⟩
    rcases List.eq_nil_or_concat ys with h | ⟨ys0, y, rfl⟩
    · subst h; simp at hys
    rw [List.concat_eq_append] at hys hy ⊢
    have hys0 : ys0.length = J := by simp at hys; omega
    rw [List.map_append, List.map_singleton, EisensteinContinuation.K.iteratedDifference_append_singleton₂]
    have hH' : IsSmoothAlongBasis (fun u => H (u * y) - H u) := isSmoothAlongBasis_sub (aSmo_comp_mul_right hH y) hH
    have := hcore (fun u => H (u * y) - H u) hH' x (C1 * ε * M) ε ys0 hε (hεm.trans (min_le_left _ _)) hys0
      (fun y' hy' => hy y' (by simp [hy'])) (fun l hl c hc =>
        hstep H hH (x * c) y ε M hε (hεm.trans (min_le_right _ _)) (hy y (by simp)) (fun l' hl' c' hc' => by
          have := hM l' hl' (c * c') (hVV (Set.mul_mem_mul hc hc'))
          rwa [← mul_assoc] at this) l hl)
    calc _ ≤ C0 * ε ^ J * (C1 * ε * M) := this
      _ = C0 * C1 * ε ^ (J + 1) * M := by ring

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
