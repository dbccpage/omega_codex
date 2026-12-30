import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section CHGaussAux

variable {F : Type*} [Field F] {v : AbsoluteValue F ℝ}

theorem nonarchimedean_finset_sum_le (hv : IsNonarchimedean v) {β : Type*} (s : Finset β) (u : β → F) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x ∈ s, v (u x) ≤ K) : v (∑ x ∈ s, u x) ≤ K :=
  Finset.sum_induction u (fun x => v x ≤ K) (fun a b ha hb => (hv a b).trans (sup_le ha hb))
    (by simpa using hK) h

theorem nonarchimedean_finset_sum_lt₂ (hv : IsNonarchimedean v) {β : Type*} (s : Finset β) (u : β → F) {K : ℝ}
    (hK : 0 < K) (h : ∀ x ∈ s, v (u x) < K) : v (∑ x ∈ s, u x) < K :=
  Finset.sum_induction u (fun x => v x < K)
    (fun a b ha hb => (hv a b).trans_lt (sup_lt_iff.mpr ⟨ha, hb⟩)) (by simpa using hK) h

theorem nonarchimedean_add_eq_left_of_lt₂ (hv : IsNonarchimedean v) {x y : F} (h : v y < v x) : v (x + y) = v x := by
  apply le_antisymm
  · exact (hv x y).trans (sup_le le_rfl h.le)
  · have h2 := hv (x + y) (-y)
    rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h2
    rcases le_sup_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h)

theorem mul_lt_mul_self_of_le_of_lt_or_lt {x y φ : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ φ) (hy : y ≤ φ)
    (h : x < φ ∨ y < φ) : x * y < φ * φ := by
  rcases h with h | h
  · calc x * y ≤ x * φ := mul_le_mul_of_nonneg_left hy hx0
      _ < φ * φ := mul_lt_mul_of_pos_right h (hx0.trans_lt h)
  · calc x * y ≤ φ * y := mul_le_mul_of_nonneg_right hx hy0
      _ < φ * φ := mul_lt_mul_of_pos_left h (hy0.trans_lt h)

theorem gaussNorm_bound_mul (hv : IsNonarchimedean v) {R B C : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {p q : PowerSeries F} (hp : ∀ n, v (PowerSeries.coeff n p) * R ^ n ≤ B)
    (hq : ∀ n, v (PowerSeries.coeff n q) * R ^ n ≤ C) :
    ∀ n, v (PowerSeries.coeff n (p * q)) * R ^ n ≤ B * C := by
  intro n
  have hRn : 0 < R ^ n := pow_pos hR n
  rw [PowerSeries.coeff_mul, ← le_div_iff₀ hRn]
  refine nonarchimedean_finset_sum_le hv _ _ (div_nonneg (mul_nonneg hB hC) hRn.le) fun x hx => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [le_div_iff₀ hRn, map_mul, ← hs, pow_add]
  calc v (PowerSeries.coeff x.1 p) * v (PowerSeries.coeff x.2 q) * (R ^ x.1 * R ^ x.2)
      = (v (PowerSeries.coeff x.1 p) * R ^ x.1) * (v (PowerSeries.coeff x.2 q) * R ^ x.2) := by
        ring
    _ ≤ B * C := mul_le_mul (hp _) (hq _) (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _)) hB

theorem gaussNorm_bound_derivativeFun (hv : IsNonarchimedean v) {R B : ℝ} (hR : 0 < R) {p : PowerSeries F}
    (hp : ∀ n, v (PowerSeries.coeff n p) * R ^ n ≤ B) :
    ∀ n, v (PowerSeries.coeff n (PowerSeries.derivativeFun p)) * R ^ n ≤ B / R := by
  intro n
  have hc : PowerSeries.coeff n (PowerSeries.derivativeFun p) =
      PowerSeries.coeff (n + 1) p * ((n : F) + 1) := PowerSeries.coeff_derivative p n
  have h1 : v ((n : F) + 1) ≤ 1 := by
    have := hv.apply_natCast_le_one (n := n + 1) (by simp) (by simp)
    simpa using this
  rw [hc, map_mul, le_div_iff₀ hR]
  calc v (PowerSeries.coeff (n + 1) p) * v ((n : F) + 1) * R ^ n * R
      ≤ v (PowerSeries.coeff (n + 1) p) * 1 * R ^ n * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (v.nonneg _)) (pow_nonneg hR.le _)) hR.le
    _ = v (PowerSeries.coeff (n + 1) p) * R ^ (n + 1) := by ring
    _ ≤ B := hp _

theorem gaussNorm_bound_smul (hv : IsNonarchimedean v) {R A B : ℝ} (hR : 0 < R) {c : F} (hc : v c ≤ A)
    (hB : 0 ≤ B) {p : PowerSeries F} (hp : ∀ n, v (PowerSeries.coeff n p) * R ^ n ≤ B) :
    ∀ n, v (PowerSeries.coeff n (c • p)) * R ^ n ≤ A * B := by
  intro n
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_mul, mul_assoc]
  exact mul_le_mul hc (hp n) (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _)) ((v.nonneg c).trans hc)

theorem gaussNorm_bound_sum (hv : IsNonarchimedean v) {β : Type*} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (s : Finset β) (u : β → PowerSeries F)
    (hu : ∀ x ∈ s, ∀ n, v (PowerSeries.coeff n (u x)) * R ^ n ≤ K) :
    ∀ n, v (PowerSeries.coeff n (∑ x ∈ s, u x)) * R ^ n ≤ K := by
  intro n
  have hRn : 0 < R ^ n := pow_pos hR n
  rw [map_sum, ← le_div_iff₀ hRn]
  exact nonarchimedean_finset_sum_le hv s _ (div_nonneg hK hRn.le) fun x hx => (le_div_iff₀ hRn).2 (hu x hx n)

theorem gaussNorm_attained_mul_self (hv : IsNonarchimedean v) {R φ : ℝ} (hR : 0 < R) (hφ : 0 < φ)
    {p : PowerSeries F} {a : ℕ}
    (hle : ∀ n, v (PowerSeries.coeff n p) * R ^ n ≤ φ)
    (hlt : ∀ n < a, v (PowerSeries.coeff n p) * R ^ n < φ)
    (heq : v (PowerSeries.coeff a p) * R ^ a = φ) :
    (∀ n, v (PowerSeries.coeff n (p * p)) * R ^ n ≤ φ * φ) ∧
    (∀ n < 2 * a, v (PowerSeries.coeff n (p * p)) * R ^ n < φ * φ) ∧
    v (PowerSeries.coeff (2 * a) (p * p)) * R ^ (2 * a) = φ * φ := by
  refine ⟨gaussNorm_bound_mul hv hR hφ.le hφ.le hle hle, ?_, ?_⟩
  · intro n hn
    have hRn : 0 < R ^ n := pow_pos hR n
    rw [PowerSeries.coeff_mul, ← lt_div_iff₀ hRn]
    refine nonarchimedean_finset_sum_lt₂ hv _ _ (div_pos (mul_pos hφ hφ) hRn) fun x hx => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [lt_div_iff₀ hRn, map_mul, ← hs, pow_add]
    have hor : x.1 < a ∨ x.2 < a := by omega
    calc v (PowerSeries.coeff x.1 p) * v (PowerSeries.coeff x.2 p) * (R ^ x.1 * R ^ x.2)
        = (v (PowerSeries.coeff x.1 p) * R ^ x.1) * (v (PowerSeries.coeff x.2 p) * R ^ x.2) := by
          ring
      _ < φ * φ := mul_lt_mul_self_of_le_of_lt_or_lt (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _))
          (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _)) (hle _) (hle _)
          (hor.imp (hlt _) (hlt _))
  · have hRn : 0 < R ^ (2 * a) := pow_pos hR _
    have hmem : (a, a) ∈ Finset.HasAntidiagonal.antidiagonal (2 * a) := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)
    have hmain : v (PowerSeries.coeff a p * PowerSeries.coeff a p) * R ^ (2 * a) = φ * φ := by
      rw [map_mul, ← heq]; ring
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hrest : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (2 * a)).erase (a, a),
        PowerSeries.coeff x.1 p * PowerSeries.coeff x.2 p) <
        v (PowerSeries.coeff a p * PowerSeries.coeff a p) := by
      have hK : v (PowerSeries.coeff a p * PowerSeries.coeff a p) = φ * φ / R ^ (2 * a) := by
        rw [eq_div_iff hRn.ne']; exact hmain
      rw [hK]
      refine nonarchimedean_finset_sum_lt₂ hv _ _ (div_pos (mul_pos hφ hφ) hRn) fun x hx => ?_
      obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [lt_div_iff₀ hRn, map_mul, ← hs, pow_add]
      have hor : x.1 < a ∨ x.2 < a := by
        by_contra hcon
        push_neg at hcon
        apply hne
        ext <;> simp <;> omega
      calc v (PowerSeries.coeff x.1 p) * v (PowerSeries.coeff x.2 p) * (R ^ x.1 * R ^ x.2)
          = (v (PowerSeries.coeff x.1 p) * R ^ x.1) * (v (PowerSeries.coeff x.2 p) * R ^ x.2) := by
            ring
        _ < φ * φ := mul_lt_mul_self_of_le_of_lt_or_lt (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _))
            (mul_nonneg (v.nonneg _) (pow_nonneg hR.le _)) (hle _) (hle _)
            (hor.imp (hlt _) (hlt _))
    rw [nonarchimedean_add_eq_left_of_lt₂ hv hrest]
    exact hmain

end CHGaussAux

theorem gauss_le {F ι : Type} [Field F] [Fintype ι] {v : AbsoluteValue F ℝ}
    (hv : IsNonarchimedean v) {f : ι → PowerSeries F} {R M A : ℝ} (hR : 0 < R)
    (h : ∀ i a, v (PowerSeries.coeff a (f i)) * (2 * R) ^ a ≤ M) (hne : ∃ i, f i ≠ 0) {w : F}
    {c : ι → ι → ι → ι → ι → F} (hc : ∀ l q r s t, v (c l q r s t) ≤ A)
    (e : ∀ l, w • f l ^ 4 = ∑ q, ∑ r, ∑ s, ∑ t,
      c l q r s t • (PowerSeries.derivativeFun (f q) * f r * f s * f t)) : v w * R ≤ A := by
  classical
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨a0, ha0⟩ : ∃ a, PowerSeries.coeff a (f i0) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hi0 (PowerSeries.ext fun n => by simpa using hcon n)
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = v (PowerSeries.coeff a0 (f i0)) * R ^ a0 := ⟨_, rfl⟩
  have ht0pos : 0 < t0 := ht0 ▸ mul_pos (v.pos ha0) (pow_pos hR _)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (M / t0) (by norm_num : (1 : ℝ) < 2)
  have htail : ∀ i a, K ≤ a → v (PowerSeries.coeff a (f i)) * R ^ a < t0 := by
    intro i a ha
    have h2 : (2 : ℝ) ^ K ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have h3 : M < t0 * 2 ^ a :=
      calc M < 2 ^ K * t0 := (div_lt_iff₀ ht0pos).mp hK
        _ ≤ 2 ^ a * t0 := mul_le_mul_of_nonneg_right h2 ht0pos.le
        _ = t0 * 2 ^ a := mul_comm _ _
    have h4 : (v (PowerSeries.coeff a (f i)) * R ^ a) * 2 ^ a ≤ M :=
      calc (v (PowerSeries.coeff a (f i)) * R ^ a) * 2 ^ a
          = v (PowerSeries.coeff a (f i)) * (2 * R) ^ a := by rw [mul_pow]; ring
        _ ≤ M := h i a
    exact lt_of_mul_lt_mul_right (h4.trans_lt h3) (by positivity)
  have hmem0 : (i0, a0) ∈ (Finset.univ : Finset ι) ×ˢ Finset.range K := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    by_contra hcon
    push_neg at hcon
    exact lt_irrefl _ (ht0 ▸ htail i0 a0 hcon)
  obtain ⟨⟨l, a1⟩, -, hmax⟩ := ((Finset.univ : Finset ι) ×ˢ Finset.range K).exists_max_image
    (fun x : ι × ℕ => v (PowerSeries.coeff x.2 (f x.1)) * R ^ x.2) ⟨_, hmem0⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = v (PowerSeries.coeff a1 (f l)) * R ^ a1 := ⟨_, rfl⟩
  have hφ0 : t0 ≤ φ := by rw [ht0, hφdef]; exact hmax _ hmem0
  have hφpos : 0 < φ := ht0pos.trans_le hφ0
  have hall : ∀ i a, v (PowerSeries.coeff a (f i)) * R ^ a ≤ φ := by
    intro i a
    by_cases ha : a < K
    · rw [hφdef]
      exact hmax (i, a) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ha⟩)
    · exact (htail i a (not_lt.mp ha)).le.trans hφ0
  have hex : ∃ a, v (PowerSeries.coeff a (f l)) * R ^ a = φ := ⟨a1, hφdef.symm⟩
  obtain ⟨a, ha_eq, ha_min⟩ : ∃ a, v (PowerSeries.coeff a (f l)) * R ^ a = φ ∧
      ∀ m < a, v (PowerSeries.coeff m (f l)) * R ^ m < φ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => lt_of_le_of_ne (hall l m) (Nat.find_min hex hm)⟩
  obtain ⟨hle2, hlt2, heq2⟩ := gaussNorm_attained_mul_self hv hR hφpos (hall l) ha_min ha_eq
  obtain ⟨-, -, heq4⟩ := gaussNorm_attained_mul_self hv hR (mul_pos hφpos hφpos) hle2 hlt2 heq2
  have hA : 0 ≤ A := (v.nonneg _).trans (hc l l l l l)
  have hBnn : 0 ≤ φ / R * φ * φ * φ :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hφpos.le hR.le) hφpos.le) hφpos.le) hφpos.le
  have hB : ∀ q r s t, ∀ n, v (PowerSeries.coeff n
      (PowerSeries.derivativeFun (f q) * f r * f s * f t)) * R ^ n ≤ φ / R * φ * φ * φ := by
    intro q r s t
    have hd := gaussNorm_bound_derivativeFun hv hR (hall q)
    have hd0 : 0 ≤ φ / R := div_nonneg hφpos.le hR.le
    exact gaussNorm_bound_mul hv hR (mul_nonneg (mul_nonneg hd0 hφpos.le) hφpos.le) hφpos.le
      (gaussNorm_bound_mul hv hR (mul_nonneg hd0 hφpos.le) hφpos.le
        (gaussNorm_bound_mul hv hR hd0 hφpos.le hd (hall r)) (hall s)) (hall t)
  have hKK : 0 ≤ A * (φ / R * φ * φ * φ) := mul_nonneg hA hBnn
  have hHrhsNonneg : ∀ n, v (PowerSeries.coeff n (∑ q, ∑ r, ∑ s, ∑ t,
      c l q r s t • (PowerSeries.derivativeFun (f q) * f r * f s * f t))) * R ^ n ≤
      A * (φ / R * φ * φ * φ) :=
    gaussNorm_bound_sum hv hR hKK Finset.univ _ fun q _ => gaussNorm_bound_sum hv hR hKK Finset.univ _ fun r _ =>
      gaussNorm_bound_sum hv hR hKK Finset.univ _ fun s _ => gaussNorm_bound_sum hv hR hKK Finset.univ _ fun t _ =>
        gaussNorm_bound_smul hv hR (hc l q r s t) hBnn (hB q r s t)
  have hRHS := hHrhsNonneg (2 * (2 * a))
  have hpow4 : f l ^ 4 = (f l * f l) * (f l * f l) := by ring
  rw [← e l, hpow4, PowerSeries.coeff_smul, smul_eq_mul, map_mul, mul_assoc, heq4] at hRHS
  have hφ4 : 0 < φ * φ * (φ * φ) := mul_pos (mul_pos hφpos hφpos) (mul_pos hφpos hφpos)
  have hre : A * (φ / R * φ * φ * φ) = A / R * (φ * φ * (φ * φ)) := by ring
  rw [hre] at hRHS
  have hw : v w ≤ A / R := le_of_mul_le_mul_right hRHS hφ4
  exact (le_div_iff₀ hR).mp hw

section CHGaussEntire

theorem taylorSeries_mul₂ {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    PowerSeries.mk (co (fun z => f z * g z)) = PowerSeries.mk (co f) * PowerSeries.mk (co g) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, co]
  rw [iteratedDeriv_fun_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : ((n.choose i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi').ne'
  have h2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac]
  field_simp

theorem taylorSeries_const_mul (c : ℂ) (f : ℂ → ℂ) :
    PowerSeries.mk (co (fun z => c * f z)) = c • PowerSeries.mk (co f) := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, co, smul_eq_mul,
    iteratedDeriv_const_mul_field]
  ring

theorem taylorSeries_sum {β : Type*} (s : Finset β) (g : β → ℂ → ℂ)
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) :
    PowerSeries.mk (co (fun z => ∑ i ∈ s, g i z)) = ∑ i ∈ s, PowerSeries.mk (co (g i)) := by
  ext n
  rw [map_sum]
  simp only [PowerSeries.coeff_mk, co]
  rw [iteratedDeriv_fun_sum (fun i hi => (hg i hi).contDiff.contDiffAt), Finset.sum_div]

theorem taylorSeries_deriv (f : ℂ → ℂ) :
    PowerSeries.mk (co (deriv f)) = PowerSeries.derivativeFun (PowerSeries.mk (co f)) := by
  ext n
  have hc : PowerSeries.coeff n (PowerSeries.derivativeFun (PowerSeries.mk (co f))) =
      PowerSeries.coeff (n + 1) (PowerSeries.mk (co f)) * ((n : ℂ) + 1) :=
    PowerSeries.coeff_derivative _ n
  rw [hc]
  simp only [PowerSeries.coeff_mk, co]
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem taylorSeries_mul_four {f1 f2 f3 f4 : ℂ → ℂ} (h1 : Differentiable ℂ f1)
    (h2 : Differentiable ℂ f2) (h3 : Differentiable ℂ f3) (h4 : Differentiable ℂ f4) :
    PowerSeries.mk (co (fun z => f1 z * f2 z * f3 z * f4 z)) =
      PowerSeries.mk (co f1) * PowerSeries.mk (co f2) * PowerSeries.mk (co f3) *
        PowerSeries.mk (co f4) := by
  rw [taylorSeries_mul₂ (f := fun z => f1 z * f2 z * f3 z) ((h1.mul h2).mul h3) h4,
    taylorSeries_mul₂ (f := fun z => f1 z * f2 z) (h1.mul h2) h3, taylorSeries_mul₂ h1 h2]

end CHGaussEntire

theorem gauss_le_entire {ι : Type} [Fintype ι] {v : AbsoluteValue ℂ ℝ}
    (hv : IsNonarchimedean v) {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) {R M A : ℝ}
    (hR : 0 < R) (h : ∀ i a, v (co (f i) a) * (2 * R) ^ a ≤ M) (hne : ∃ i, f i 0 ≠ 0) {w : ℂ}
    {c : ι → ι → ι → ι → ι → ℂ} (hc : ∀ l q r s t, v (c l q r s t) ≤ A)
    (e : ∀ l z, w * f l z ^ 4 = ∑ q, ∑ r, ∑ s, ∑ t,
      c l q r s t * (deriv (f q) z * f r z * f s z * f t z)) : v w * R ≤ A := by
  classical
  have hfd : ∀ i, Differentiable ℂ (deriv (f i)) := fun i => (hf i).deriv
  have hd4 : ∀ l q r s t, Differentiable ℂ
      (fun z => c l q r s t * (deriv (f q) z * f r z * f s z * f t z)) := fun l q r s t =>
    ((((hfd q).mul (hf r)).mul (hf s)).mul (hf t)).const_mul _
  refine gauss_le (F := ℂ) (f := fun i => PowerSeries.mk (co (f i))) hv hR (M := M) ?_ ?_ hc ?_
  · intro i a
    show v (PowerSeries.coeff a (PowerSeries.mk (co (f i)))) * (2 * R) ^ a ≤ M
    rw [PowerSeries.coeff_mk]
    exact h i a
  · obtain ⟨i, hi⟩ := hne
    refine ⟨i, fun h0 => hi ?_⟩
    have := congrArg (PowerSeries.coeff 0) h0
    simpa [co] using this
  · intro l
    have key := congrArg (fun g : ℂ → ℂ => PowerSeries.mk (co g)) (funext (e l))
    have hL : PowerSeries.mk (co (fun z => w * f l z ^ 4)) =
        w • PowerSeries.mk (co (f l)) ^ 4 := by
      rw [taylorSeries_const_mul]
      congr 1
      have : (fun z => f l z ^ 4) = fun z => f l z * f l z * f l z * f l z := by
        funext z; ring
      rw [this, taylorSeries_mul_four (hf l) (hf l) (hf l) (hf l)]
      ring
    have hR' : PowerSeries.mk (co (fun z => ∑ q, ∑ r, ∑ s, ∑ t,
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z))) =
        ∑ q, ∑ r, ∑ s, ∑ t, c l q r s t • (PowerSeries.derivativeFun (PowerSeries.mk (co (f q))) *
          PowerSeries.mk (co (f r)) * PowerSeries.mk (co (f s)) * PowerSeries.mk (co (f t))) := by
      rw [taylorSeries_sum Finset.univ (fun q z => ∑ r, ∑ s, ∑ t,
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z))
        (fun q _ => Differentiable.fun_sum fun r _ => Differentiable.fun_sum fun s _ =>
          Differentiable.fun_sum fun t _ => hd4 l q r s t)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [taylorSeries_sum Finset.univ (fun r z => ∑ s, ∑ t,
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z))
        (fun r _ => Differentiable.fun_sum fun s _ => Differentiable.fun_sum fun t _ => hd4 l q r s t)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [taylorSeries_sum Finset.univ (fun s z => ∑ t,
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z))
        (fun s _ => Differentiable.fun_sum fun t _ => hd4 l q r s t)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [taylorSeries_sum Finset.univ (fun t z =>
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z)) (fun t _ => hd4 l q r s t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [taylorSeries_const_mul, taylorSeries_mul_four (hfd q) (hf r) (hf s) (hf t), taylorSeries_deriv]
    exact hL.symm.trans (key.trans hR')

end MumfordTateTateForms
