import Mathlib

open Filter Complex MeasureTheory Set
open scoped Topology ContDiff Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TracePairingFourierBound

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma contDiff_of_contDiffAt_tsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {n : ℕ∞ω}
    (h : ∀ x ∈ tsupport f, ContDiffAt ℝ n f x) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (i : ℕ) : iteratedDeriv i (fun u : ℝ => cexp (c * u)) = fun u : ℝ => c ^ i * cexp (c * u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    have := (h1.cexp).const_mul (c ^ i)
    rw [this.deriv]; ring

lemma exp_bd (t : ℝ) (i N : ℕ) (hi : i ≤ N) (u : ℝ) :
    ‖iteratedFDeriv ℝ i (fun u : ℝ => cexp (I * t * u)) u‖ ≤ (1 + |t|) ^ N := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul_ofReal]
  have e : ‖cexp (I * t * u)‖ = 1 := by
    have : I * t * u = ((t * u : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, norm_pow, e, mul_one, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |t| ^ i ≤ (1 + |t|) ^ i := pow_le_pow_left₀ (abs_nonneg t) (by linarith) i
    _ ≤ (1 + |t|) ^ N := pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi

lemma contDiff_cexp_I_mul (t : ℝ) : ContDiff ℝ ∞ (fun u : ℝ => cexp (I * t * u)) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma exists_bound_on_compact_of_le {F : ℕ → Type} [∀ i, NormedAddCommGroup (F i)] (K U : Set V) (hK : IsCompact K) (hKU : K ⊆ U) (g : ∀ i, V → F i)
    (hg : ∀ i, ContinuousOn (g i) U) (N : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ N, ∀ x ∈ K, ‖g i x‖ ≤ B := by
  choose C hC using fun i => hK.exists_bound_of_continuousOn ((hg i).mono hKU)
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |C i|, ?_, fun i hi x hx => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (N + 1), |C i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 : |C i| ≤ ∑ i ∈ Finset.range (N + 1), |C i| :=
      Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith [hC i x hx, le_abs_self (C i)]

theorem osc (b : V → ℂ) (l : V → ℝ) (U : Set V) (hU : IsOpen U) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hbU : tsupport b ⊆ U) (hl : ContDiffOn ℝ ∞ l U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ p ≤ N, ∀ y, ‖iteratedFDeriv ℝ p (fun y => b y * cexp (I * t * l y)) y‖ ≤ C * (1 + |t|) ^ N := by
  have uU := hU.uniqueDiffOn (𝕜 := ℝ)
  obtain ⟨B, hB1, hB⟩ := exists_bound_on_compact_of_le (tsupport b) U hc hbU (fun i => iteratedFDerivWithin ℝ i b U)
    (fun i => hb.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uU) N
  obtain ⟨D, hD1, hD⟩ := exists_bound_on_compact_of_le (tsupport b) U hc hbU (fun i => iteratedFDerivWithin ℝ i l U)
    (fun i => hl.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uU) N
  refine ⟨2 ^ N * B * (N ! * D ^ N), by positivity, fun t p hp y => ?_⟩
  have hT : (0 : ℝ) ≤ (1 + |t|) ^ N := by positivity
  by_cases hy : y ∈ tsupport b
  swap
  · have h0 : iteratedFDeriv ℝ p (fun y => b y * cexp (I * t * l y)) y = 0 := by
      by_contra hne
      have := support_iteratedFDeriv_subset (𝕜 := ℝ) p (Function.mem_support.2 hne)
      exact hy (tsupport_mul_subset_left this)
    rw [h0, norm_zero]; positivity
  have hyU := hbU hy
  have he : ContDiffOn ℝ ∞ (fun y => cexp (I * t * l y)) U := (contDiff_cexp_I_mul t).comp_contDiffOn hl
  have hE : ∀ m ≤ N, ‖iteratedFDerivWithin ℝ m (fun y => cexp (I * t * l y)) U y‖ ≤ N ! * D ^ N * (1 + |t|) ^ N := by
    intro m hm
    have := norm_iteratedFDerivWithin_comp_le (g := fun u : ℝ => cexp (I * t * u)) (f := l) (n := m) (N := ∞) (t := univ) (s := U) (x := y)
      (C := (1 + |t|) ^ N) (D := D) (contDiff_cexp_I_mul t).contDiffOn hl (by exact_mod_cast le_top) uniqueDiffOn_univ uU (mapsTo_univ _ _) hyU
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact exp_bd t i N (hi.trans hm) _)
      (fun i h1 hi => (hD i (hi.trans hm) y hy).trans (le_self_pow₀ hD1 (by omega)))
    refine this.trans ?_
    have f1 : (m ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le hm
    have f2 : D ^ m ≤ D ^ N := pow_le_pow_right₀ hD1 hm
    calc (m ! : ℝ) * (1 + |t|) ^ N * D ^ m ≤ N ! * (1 + |t|) ^ N * D ^ N := by gcongr
      _ = _ := by ring
  rw [← iteratedFDerivWithin_of_isOpen p hU hyU]
  refine (norm_iteratedFDerivWithin_mul_le hb.contDiffOn he uU hyU (n := p) (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i b U y‖ * ‖iteratedFDerivWithin ℝ (p - i) (fun y => cexp (I * t * l y)) U y‖
      ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * B * (N ! * D ^ N * (1 + |t|) ^ N) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ p := by have := Finset.mem_range.1 hi; omega
        have a1 := hB i (hi'.trans hp) y hy
        have a2 := hE (p - i) (by omega)
        gcongr
    _ = 2 ^ p * B * (N ! * D ^ N * (1 + |t|) ^ N) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) = 2 ^ p := by exact_mod_cast Nat.sum_range_choose p
        rw [this]
    _ ≤ 2 ^ N * B * (N ! * D ^ N * (1 + |t|) ^ N) := by
        have : (2 : ℝ) ^ p ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hp
        gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.TracePairingFourierBound
