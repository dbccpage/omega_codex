import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
section
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.EntireFunctionGluing
open CompletedLFunctionResults (pol)

theorem pol_zero (s : ℂ) : pol 0 s = 1 := by simp [pol]

theorem pol_cons (z : ℂ) (r : Multiset ℂ) (s : ℂ) : pol (z ::ₘ r) s = (s - z) * pol r s := by
  simp [pol]

theorem pol_ne (r : Multiset ℂ) (s : ℂ) (h : ∀ z ∈ r, z ≠ s) : pol r s ≠ 0 := by
  unfold pol
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
  exact h z hz (sub_eq_zero.1 hz0).symm

theorem dsl (G : ℂ → ℂ) (hG : Differentiable ℂ G) (z : ℂ) (hz : G z = 0) :
    Differentiable ℂ (dslope G z) ∧ ∀ s, G s = (s - z) * dslope G z s := by
  refine ⟨?_, fun s => ?_⟩
  · have := (differentiableOn_dslope (f := G) (s := Set.univ) (c := z) Filter.univ_mem).2 hG.differentiableOn
    exact fun x => (this x (Set.mem_univ x)).differentiableAt Filter.univ_mem
  · have := sub_smul_dslope G z s
    rw [hz, sub_zero, smul_eq_mul] at this
    exact this.symm

theorem sum_analyticOrderAt_dslope_lt (Z : Finset ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ G) (hT : ∀ z ∈ Z, analyticOrderAt G z ≠ ⊤)
    (z : ℂ) (hz : z ∈ Z) (hGz : G z = 0) :
    (∀ w ∈ Z, analyticOrderAt (dslope G z) w ≠ ⊤) ∧
    ∑ w ∈ Z, (analyticOrderAt (dslope G z) w).toNat < ∑ w ∈ Z, (analyticOrderAt G w).toNat := by
  obtain ⟨hd, heq⟩ := dsl G hG z hGz
  have hfun : G = (fun s => s - z) * dslope G z := funext fun s => by rw [Pi.mul_apply, heq s]
  have hl : Differentiable ℂ (fun s : ℂ => s - z) := by fun_prop
  have hord : ∀ w, analyticOrderAt G w = analyticOrderAt (fun s : ℂ => s - z) w + analyticOrderAt (dslope G z) w := by
    intro w
    conv_lhs => rw [hfun]
    exact analyticOrderAt_mul (hl.analyticAt w) (hd.analyticAt w)
  have hT2 : ∀ w ∈ Z, analyticOrderAt (fun s : ℂ => s - z) w ≠ ⊤ ∧ analyticOrderAt (dslope G z) w ≠ ⊤ := by
    intro w hw
    have := hT w hw
    rw [hord w] at this
    exact ⟨fun h => this (by rw [h, top_add]), fun h => this (by rw [h, add_top])⟩
  have hnat : ∀ w ∈ Z, (analyticOrderAt G w).toNat =
      (analyticOrderAt (fun s : ℂ => s - z) w).toNat + (analyticOrderAt (dslope G z) w).toNat := by
    intro w hw
    rw [hord w, ENat.toNat_add (hT2 w hw).1 (hT2 w hw).2]
  refine ⟨fun w hw => (hT2 w hw).2, Finset.sum_lt_sum (fun w hw => by rw [hnat w hw]; omega) ⟨z, hz, ?_⟩⟩
  rw [hnat z hz]
  have h1 : analyticOrderAt (fun s : ℂ => s - z) z ≠ 0 :=
    analyticOrderAt_ne_zero.2 ⟨hl.analyticAt z, by simp⟩
  have h2 : (analyticOrderAt (fun s : ℂ => s - z) z).toNat ≠ 0 := by
    rw [Ne, ENat.toNat_eq_zero]
    exact fun h => h.elim h1 (hT2 z hz).1
  omega

theorem factor_step (Z : Finset ℂ) : ∀ (n : ℕ) (G : ℂ → ℂ), Differentiable ℂ G → (∀ z ∈ Z, analyticOrderAt G z ≠ ⊤) →
    ∑ z ∈ Z, (analyticOrderAt G z).toNat ≤ n →
    ∃ (r : Multiset ℂ) (G₁ : ℂ → ℂ), (∀ z ∈ r, z ∈ Z) ∧ Differentiable ℂ G₁ ∧ (∀ s, G s = pol r s * G₁ s) ∧
      ∀ z ∈ Z, G₁ z ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro G hG hT hn
    by_cases h0 : ∀ z ∈ Z, G z ≠ 0
    · exact ⟨0, G, by simp, hG, fun s => by simp [pol_zero], h0⟩
    push Not at h0
    obtain ⟨z, hz, hGz⟩ := h0
    have := (sum_analyticOrderAt_dslope_lt Z G hG hT z hz hGz).2
    omega
  | succ n ih =>
    intro G hG hT hn
    by_cases h0 : ∀ z ∈ Z, G z ≠ 0
    · exact ⟨0, G, by simp, hG, fun s => by simp [pol_zero], h0⟩
    push Not at h0
    obtain ⟨z, hz, hGz⟩ := h0
    obtain ⟨hT2, hlt⟩ := sum_analyticOrderAt_dslope_lt Z G hG hT z hz hGz
    obtain ⟨hd, heq⟩ := dsl G hG z hGz
    obtain ⟨r, G₁, hr, hG₁, hEq, hne⟩ := ih (dslope G z) hd hT2 (by omega)
    refine ⟨z ::ₘ r, G₁, ?_, hG₁, fun s => ?_, hne⟩
    · intro w hw
      rcases Multiset.mem_cons.1 hw with h | h
      · exact h ▸ hz
      · exact hr w h
    · rw [heq s, hEq s, pol_cons]; ring

end CompletedLFunctionTheory.EntireFunctionGluing
end
end
section
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.EntireFunctionGluing
open CompletedLFunctionResults (pol Growth)

theorem gam_cons (u : ℂ) (X : Multiset ℂ) (s : ℂ) : gam (u ::ₘ X) s = (Gammaℝ (s + u))⁻¹ * gam X s := by
  simp [gam]

theorem gam_diff (X : Multiset ℂ) : Differentiable ℂ (gam X) := by
  induction X using Multiset.induction_on with
  | empty =>
    have : gam 0 = fun _ => 1 := funext fun s => by simp [gam]
    rw [this]; fun_prop
  | cons u X ih =>
    have : gam (u ::ₘ X) = fun s => (Gammaℝ (s + u))⁻¹ * gam X s := funext (gam_cons u X)
    rw [this]
    exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const u)).mul ih

theorem gam_zero (X : Multiset ℂ) (s : ℂ) (h : gam X s = 0) : ∃ u ∈ X, ∃ n : ℕ, s + u = -(2 * n) := by
  unfold gam at h
  obtain ⟨u, hu, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  exact ⟨u, hu, Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 h0)⟩

theorem ord_ne_top (G : ℂ → ℂ) (hG : Differentiable ℂ G) (x : ℂ) (hx : G x ≠ 0) (z : ℂ) :
    analyticOrderAt G z ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ) (fun w _ => hG.analyticAt w) isPreconnected_univ
    (Set.mem_univ x) (Set.mem_univ z) (by rw [analyticOrderAt_eq_zero.2 (Or.inr hx)]; exact ENat.zero_ne_top)

def PolynomialBoundInStrip (x y : ℝ) (f : ℂ → ℂ) (n : ℤ) : Prop :=
  ∃ T C : ℝ, ∀ s : ℂ, x ≤ s.re → s.re ≤ y → T ≤ |s.im| → ‖f s‖ ≤ C * (1 + |s.im|) ^ n

theorem PolynomialBoundInStrip.mul {x y : ℝ} {f g : ℂ → ℂ} {n m : ℤ} (hf : PolynomialBoundInStrip x y f n) (hg : PolynomialBoundInStrip x y g m) :
    PolynomialBoundInStrip x y (fun s => f s * g s) (n + m) := by
  obtain ⟨T₁, C₁, h₁⟩ := hf
  obtain ⟨T₂, C₂, h₂⟩ := hg
  refine ⟨max T₁ T₂, C₁ * C₂, fun s hx hy hT => ?_⟩
  have a1 := h₁ s hx hy (le_trans (le_max_left _ _) hT)
  have a2 := h₂ s hx hy (le_trans (le_max_right _ _) hT)
  have hD : (1 + |s.im|) ≠ 0 := by positivity
  rw [norm_mul, zpow_add₀ hD]
  calc ‖f s‖ * ‖g s‖ ≤ (C₁ * (1 + |s.im|) ^ n) * (C₂ * (1 + |s.im|) ^ m) :=
        mul_le_mul a1 a2 (norm_nonneg _) (le_trans (norm_nonneg _) a1)
    _ = _ := by ring

theorem PolynomialBoundInStrip.lin (x y : ℝ) (z : ℂ) : PolynomialBoundInStrip x y (fun s => s - z) 1 := by
  refine ⟨0, |x| + |y| + ‖z‖ + 1, fun s hx hy _ => ?_⟩
  have h1 : ‖s - z‖ ≤ ‖s‖ + ‖z‖ := norm_sub_le _ _
  have h2 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
  have h3 : |s.re| ≤ |x| + |y| := by
    rw [abs_le]; constructor <;> cases abs_cases x <;> cases abs_cases y <;> linarith
  have h4 := abs_nonneg s.im
  have h5 := norm_nonneg z
  rw [zpow_one]
  nlinarith [abs_nonneg x, abs_nonneg y]

theorem PolynomialBoundInStrip.pol (x y : ℝ) (r : Multiset ℂ) : PolynomialBoundInStrip x y (CompletedLFunctionResults.pol r) (Multiset.card r) := by
  induction r using Multiset.induction_on with
  | empty => exact ⟨0, 1, fun s _ _ _ => by simp [pol_zero]⟩
  | cons z r ih =>
    have := (PolynomialBoundInStrip.lin x y z).mul ih
    have e : CompletedLFunctionResults.pol (z ::ₘ r) = fun s => (s - z) * CompletedLFunctionResults.pol r s := funext (pol_cons z r)
    rw [e, Multiset.card_cons]
    convert this using 2
    push_cast; ring

theorem PolynomialBoundInStrip.gam (hD : Decay) (u : ℂ) (x y : ℝ) (M : ℕ) : PolynomialBoundInStrip x y (fun s => Gammaℝ (s + u)) (-(M : ℤ)) := by
  obtain ⟨C, hC⟩ := hD (x + u.re) (y + u.re) M
  refine ⟨2 * |u.im| + 1, C * 2 ^ M, fun s hx hy hT => ?_⟩
  have hre1 : x + u.re ≤ (s + u).re := by simp; linarith
  have hre2 : (s + u).re ≤ y + u.re := by simp; linarith
  have him : (1 + |s.im|) / 2 ≤ |(s + u).im| := by
    simp only [add_im]
    have := abs_sub_abs_le_abs_add s.im u.im
    have := abs_nonneg u.im
    have : |s.im| - |u.im| ≤ |s.im + u.im| := by
      have := abs_add_le (s.im + u.im) (-u.im)
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    linarith
  have h1 : 1 ≤ |(s + u).im| := by have := abs_nonneg u.im; linarith
  have hb := hC (s + u) hre1 hre2 h1
  have hpos : 0 < 1 + |s.im| := by positivity
  have hp2 : ((1 + |s.im|) / 2) ^ M ≤ |(s + u).im| ^ M := pow_le_pow_left₀ (by positivity) him M
  have hq : ‖Gammaℝ (s + u)‖ * ((1 + |s.im|) / 2) ^ M ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)) hb
  rw [zpow_neg, zpow_natCast, div_pow] at *
  have hpm : 0 < (1 + |s.im|) ^ M := pow_pos hpos M
  have h2m : (0 : ℝ) < 2 ^ M := by positivity
  rw [mul_div_assoc'] at hq
  rw [div_le_iff₀ h2m] at hq
  rw [← div_eq_mul_inv, le_div_iff₀ hpm]
  nlinarith

theorem PolynomialBoundInStrip.prod (hD : Decay) (x y : ℝ) (X : Multiset ℂ) :
    PolynomialBoundInStrip x y (fun s => (X.map fun u => Gammaℝ (s + u)).prod) 0 := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0, 1, fun s _ _ _ => by simp⟩
  | cons u X ih =>
    have := (PolynomialBoundInStrip.gam hD u x y 0).mul ih
    simp only [Nat.cast_zero, neg_zero, zero_add] at this
    simpa [Multiset.map_cons, Multiset.prod_cons] using this

theorem growth_of (E : ℂ → ℂ) (hE : Continuous E) (h : ∀ x y : ℝ, PolynomialBoundInStrip x y E 0) : Growth E 0 := by
  intro x y
  obtain ⟨T, C, hC⟩ := h x y
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (|x| + |y| + |T|)).exists_bound_of_continuousOn hE.continuousOn
  refine ⟨max K C, fun s hx hy => ?_⟩
  simp only [Pi.zero_apply, pow_zero, mul_one]
  by_cases hT : T ≤ |s.im|
  · have := hC s hx hy hT
    simp only [zpow_zero, mul_one] at this
    exact le_trans this (le_max_right _ _)
  · apply le_trans (hK s _) (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h3 : |s.re| ≤ |x| + |y| := by
      rw [abs_le]; constructor <;> cases abs_cases x <;> cases abs_cases y <;> linarith
    have : |s.im| ≤ |T| := le_trans (le_of_lt (not_le.1 hT)) (le_abs_self T)
    linarith

end CompletedLFunctionTheory.EntireFunctionGluing
end
end
section
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.EntireFunctionGluing
open CompletedLFunctionResults (pol Growth)

theorem pol_diff (r : Multiset ℂ) : Differentiable ℂ (pol r) := by
  induction r using Multiset.induction_on with
  | empty =>
    have : pol 0 = fun _ => 1 := funext pol_zero
    rw [this]; fun_prop
  | cons z r ih =>
    have : pol (z ::ₘ r) = fun s => (s - z) * pol r s := funext (pol_cons z r)
    rw [this]
    exact (differentiable_id.sub_const z).mul ih

theorem gam_inv (X : Multiset ℂ) (s : ℂ) : (gam X s)⁻¹ = (X.map fun u => Gammaℝ (s + u)).prod := by
  simp [gam, Multiset.prod_map_inv]

theorem im_le_sum (X : Multiset ℂ) : ∀ u ∈ X, |u.im| ≤ (X.map fun u => |u.im|).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons v X ih =>
    intro u hu
    have h0 : 0 ≤ (X.map fun u => |u.im|).sum := Multiset.sum_nonneg (fun a ha => by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 ha; exact abs_nonneg _)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.1 hu with h | h
    · subst h; linarith
    · have := ih u h; linarith [abs_nonneg v.im]

theorem gam_ne_of_im (X : Multiset ℂ) (s : ℂ) (h : (X.map fun u => |u.im|).sum < |s.im|) : gam X s ≠ 0 := by
  intro h0
  obtain ⟨u, hu, n, hn⟩ := gam_zero X s h0
  have him : s.im = -u.im := by
    have := congrArg Complex.im hn
    simp at this; linarith
  have := im_le_sum X u hu
  rw [him, abs_neg] at h
  linarith

theorem zero_re_lt (X : Multiset ℂ) (hX : ∀ u ∈ X, -1 < u.re) (z : ℂ) (h : gam X z = 0) : z.re < 1 := by
  obtain ⟨u, hu, n, hn⟩ := gam_zero X z h
  have := congrArg Complex.re hn
  simp at this
  have := hX u hu
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem zero_re_pos (X' : Multiset ℂ) (hX : ∀ u ∈ X', -1 < u.re) (z : ℂ) (h : gam X' (1 - z) = 0) : 0 < z.re := by
  obtain ⟨u, hu, n, hn⟩ := gam_zero X' (1 - z) h
  have := congrArg Complex.re hn
  simp at this
  have := hX u hu
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem common_mem (X X' : Multiset ℂ) (hX : ∀ u ∈ X, -1 < u.re) (hX' : ∀ u ∈ X', -1 < u.re) (z : ℂ)
    (h : gam X z = 0) (h' : gam X' (1 - z) = 0) : z ∈ X.map (fun u => -u) := by
  have hp := zero_re_pos X' hX' z h'
  obtain ⟨u, hu, n, hn⟩ := gam_zero X z h
  have hre := congrArg Complex.re hn
  simp at hre
  have := hX u hu
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    linarith
  subst hn0
  refine Multiset.mem_map.2 ⟨u, hu, ?_⟩
  simp at hn
  linear_combination -hn

end CompletedLFunctionTheory.EntireFunctionGluing
end
end
