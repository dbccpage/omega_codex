import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EntireFunctionZeros
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open CompletedLFunctionResults (pol Growth)
open CompletedLFunctionTheory.EntireFunctionGluing

theorem glue : Glue := by
  intro hD X X' F F' a B hX hXr hX'r hF hF' hPF ha hB hnz hFE
  set Z : Finset ℂ := (X.map (fun u => -u)).toFinset.filter (fun z => gam X z = 0 ∧ gam X' (1 - z) = 0) with hZdef
  have hZ : ∀ z, gam X z = 0 → gam X' (1 - z) = 0 → z ∈ Z := fun z h h' =>
    Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (common_mem X X' hXr hX'r z h h'), h, h'⟩
  have hZ' : ∀ z ∈ Z, gam X z = 0 ∧ gam X' (1 - z) = 0 := fun z hz => (Finset.mem_filter.1 hz).2
  have hG1 : gam X 1 ≠ 0 := fun h => by have := zero_re_lt X hXr 1 h; simp at this
  obtain ⟨r, G₁, hrZ, hG₁, hGeq, hG₁ne⟩ := factor_step Z _ (gam X) (gam_diff X)
    (fun z _ => ord_ne_top _ (gam_diff X) 1 hG1 z) le_rfl
  have hr : ∀ z ∈ r, 0 < z.re ∧ z.re < 1 ∧ gam X z = 0 ∧ gam X' (1 - z) = 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hZ' z (hrZ z hz)
    exact ⟨zero_re_pos X' hX'r z h2, zero_re_lt X hXr z h1, h1, h2⟩
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ → ℂ, ∀ s, c s = a * (B : ℂ) ^ s := ⟨_, fun s => rfl⟩
  have hcne : ∀ s, c s ≠ 0 := fun s => by
    rw [hcdef]; exact mul_ne_zero ha (by rw [Complex.cpow_def_of_ne_zero hB0]; exact Complex.exp_ne_zero _)
  have hcd : Differentiable ℂ c := by
    have : c = fun s => a * (B : ℂ) ^ s := funext hcdef
    rw [this]; exact (differentiable_const a).mul (differentiable_id.const_cpow (Or.inl hB0))
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, ∀ s, H s = gam X' (1 - s) := ⟨_, fun s => rfl⟩
  have hHd : Differentiable ℂ H := by
    have : H = fun s => gam X' (1 - s) := funext hHdef
    rw [this]; exact (gam_diff X').comp ((differentiable_const 1).sub differentiable_id)
  obtain ⟨K, hKdef⟩ : ∃ K : ℂ → ℂ, ∀ s, K s = pol r s * c s * F' (1 - s) := ⟨_, fun s => rfl⟩
  have hKd : Differentiable ℂ K := by
    have : K = fun s => pol r s * c s * F' (1 - s) := funext hKdef
    rw [this]; exact ((pol_diff r).mul hcd).mul (hF'.comp ((differentiable_const 1).sub differentiable_id))
  have hFH : ∀ s, F s * H s = K s * G₁ s := fun s => by
    rw [hHdef, hKdef, hFE s, ← hcdef, hGeq s]; ring
  have hcop : ∀ s, G₁ s = 0 → H s ≠ 0 := fun s h hH => by
    have h1 : gam X s = 0 := by rw [hGeq s, h, mul_zero]
    exact hG₁ne s (hZ s h1 (by rw [← hHdef]; exact hH)) h
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ → ℂ, ∀ s, E s = if G₁ s ≠ 0 then F s / G₁ s else K s / H s := ⟨_, fun s => rfl⟩
  have hEG₁ : ∀ s, E s * G₁ s = F s := fun s => by
    by_cases h : G₁ s = 0
    · have hH := hcop s h
      have : F s * H s = 0 := by rw [hFH s, h, mul_zero]
      rw [h, mul_zero, (mul_eq_zero.1 this).resolve_right hH]
    · rw [hEdef s, if_pos h, div_mul_cancel₀ _ h]
  have hEH : ∀ s, E s * H s = K s := fun s => by
    by_cases h : G₁ s = 0
    · rw [hEdef s, if_neg (not_not.2 h), div_mul_cancel₀ _ (hcop s h)]
    · rw [hEdef s, if_pos h, div_mul_eq_mul_div, hFH s, mul_div_assoc, div_self h, mul_one]
  have hEd : Differentiable ℂ E := by
    intro z
    by_cases h : G₁ z = 0
    · have ev := hHd.continuous.continuousAt.eventually_ne (hcop z h)
      refine ((hKd z).div (hHd z) (hcop z h)).congr_of_eventuallyEq (ev.mono fun s hs => ?_)
      exact eq_div_of_mul_eq hs (hEH s)
    · have ev := hG₁.continuous.continuousAt.eventually_ne h
      refine ((hF z).div (hG₁ z) h).congr_of_eventuallyEq (ev.mono fun s hs => ?_)
      rw [hEdef s, if_pos hs, Pi.div_apply]
  have hEG : ∀ s, E s * gam X s = pol r s * F s := fun s => by
    rw [hGeq s, ← hEG₁ s]; ring
  obtain ⟨E', hE'def⟩ : ∃ E' : ℂ → ℂ, ∀ s, E' s = E (1 - s) / c (1 - s) := ⟨_, fun s => rfl⟩
  have hE'd : Differentiable ℂ E' := by
    have : E' = fun s => E (1 - s) / c (1 - s) := funext hE'def
    rw [this]
    have hl : Differentiable ℂ (fun s : ℂ => 1 - s) := (differentiable_const 1).sub differentiable_id
    exact (hEd.comp hl).div (hcd.comp hl) (fun s => hcne _)
  have hE'X : ∀ s, E' s * gam X' s = pol r (1 - s) * F' s := fun s => by
    have h1 := hEH (1 - s)
    rw [hHdef, hKdef, sub_sub_cancel] at h1
    rw [hE'def, div_mul_eq_mul_div, h1, div_eq_iff (hcne _)]; ring
  have hEfe : ∀ s, E s = a * (B : ℂ) ^ s * E' (1 - s) := fun s => by
    rw [hE'def, sub_sub_cancel, ← hcdef, mul_div_cancel₀ _ (hcne s)]
  have hPE : ∀ x y, PolynomialBoundInStrip x y E 0 := by
    intro x y
    obtain ⟨u0, hu0⟩ := Multiset.exists_mem_of_ne_zero hX
    obtain ⟨X0, hX0⟩ := Multiset.exists_cons_of_mem hu0
    obtain ⟨C₁, N, hC₁⟩ := hPF x y
    have hFb : PolynomialBoundInStrip x y F N := ⟨0, C₁, fun s hx hy _ => by rw [zpow_natCast]; exact hC₁ s hx hy⟩
    have P := (((PolynomialBoundInStrip.pol x y r).mul hFb).mul (PolynomialBoundInStrip.gam hD u0 x y (Multiset.card r + N))).mul (PolynomialBoundInStrip.prod hD x y X0)
    have e : ((Multiset.card r : ℤ) + N + -((Multiset.card r + N : ℕ) : ℤ) + 0) = 0 := by push_cast; ring
    rw [e] at P
    obtain ⟨T, C, hC⟩ := P
    refine ⟨max T ((X.map fun u => |u.im|).sum + 1), C, fun s hx hy hT => ?_⟩
    have hg : gam X s ≠ 0 := gam_ne_of_im X s (by linarith [le_max_right T ((X.map fun u => |u.im|).sum + 1)])
    have hEs : E s = pol r s * F s * (gam X s)⁻¹ := by rw [← hEG s]; field_simp
    rw [hEs, gam_inv, hX0, Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
    exact hC s hx hy (le_trans (le_max_left _ _) hT)
  have hGrE : Growth E 0 := growth_of E hEd.continuous hPE
  have hGrE' : Growth E' 0 := by
    apply growth_of E' hE'd.continuous
    intro x y
    obtain ⟨T, C, hC⟩ := hPE (1 - y) (1 - x)
    have hm : 0 < min (B ^ (1 - y)) (B ^ (1 - x)) := lt_min (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hB _)
    refine ⟨T, C / (‖a‖ * min (B ^ (1 - y)) (B ^ (1 - x))), fun s hx hy hT => ?_⟩
    have h1 := hC (1 - s) (by simp; linarith) (by simp; linarith) (by simpa using hT)
    simp only [zpow_zero, mul_one] at h1 ⊢
    have hnc : ‖a‖ * min (B ^ (1 - y)) (B ^ (1 - x)) ≤ ‖c (1 - s)‖ := by
      rw [hcdef, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hB]
      gcongr
      by_cases hB1 : 1 ≤ B
      · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hB1 (by simp; linarith))
      · exact le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_exponent_ge hB (le_of_not_ge hB1) (by simp; linarith))
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h1
    have hpos : 0 < ‖a‖ * min (B ^ (1 - y)) (B ^ (1 - x)) := mul_pos (norm_pos_iff.2 ha) hm
    rw [hE'def, norm_div]
    calc ‖E (1 - s)‖ / ‖c (1 - s)‖ ≤ C / ‖c (1 - s)‖ := by gcongr
      _ ≤ C / (‖a‖ * min (B ^ (1 - y)) (B ^ (1 - x))) := by gcongr
  refine ⟨r, E, E', hr, hEd, hE'd, hGrE, hGrE', hEG, hE'X, hEfe, fun s hs => ?_⟩
  rcases hs with h | h
  · rw [hEfe s]
    have h1 : 1 ≤ (1 - s).re := by simp; linarith
    have hF'ne := (hnz (1 - s) h1).2
    have hp : pol r s ≠ 0 := pol_ne r s (fun z hz he => by have := (hr z hz).1; rw [he] at this; linarith)
    have h2 := hE'X (1 - s)
    rw [sub_sub_cancel] at h2
    refine mul_ne_zero (by rw [← hcdef]; exact hcne s) (fun h0 => ?_)
    rw [h0, zero_mul] at h2
    exact mul_ne_zero hp hF'ne h2.symm
  · have hFne := (hnz s h).1
    have hp : pol r s ≠ 0 := pol_ne r s (fun z hz he => by have := (hr z hz).2.1; rw [he] at this; linarith)
    intro h0
    have h2 := hEG s
    rw [h0, zero_mul] at h2
    exact mul_ne_zero hp hFne h2.symm

end CompletedLFunctionTheory
