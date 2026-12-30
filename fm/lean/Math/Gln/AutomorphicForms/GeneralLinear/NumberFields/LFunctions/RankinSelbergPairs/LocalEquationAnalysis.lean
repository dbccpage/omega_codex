import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLine

open Filter Complex Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Equation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SelbergMembership (ig)

theorem ident {U V : Set ℂ} (o : IsOpen U) (c : Convex ℝ U) (o' : IsOpen V) {z : ℂ} (zU : z ∈ U) (zV : z ∈ V) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ s ∈ V, f s = g s) : ∀ s ∈ U, f s = g s :=
  (hf.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd o) c.isPreconnected zU (mem_of_superset (o'.mem_nhds zV) h)

theorem oGt (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re
theorem oLt (a : ℝ) : IsOpen {s : ℂ | s.re < a} := isOpen_lt continuous_re continuous_const

theorem cancel {U : Set ℂ} (o : IsOpen U) (c : Convex ℝ U) {z : ℂ} (zU : z ∈ U) {b f g : ℂ → ℂ} (hb : Differentiable ℂ b) (b0 : ∃ s, b s ≠ 0) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ s ∈ U, b s * f s = b s * g s) : ∀ s ∈ U, f s = g s := by
  rcases (hb.differentiableOn.analyticOnNhd o).eq_zero_or_eq_zero_of_mul_eq_zero ((hf.sub hg).analyticOnNhd o) (fun s hs => by
    rw [Pi.sub_apply, mul_sub, h s hs, sub_self]) c.isPreconnected with e | e
  · obtain ⟨s, hs⟩ := b0
    exact (hs (ident isOpen_univ convex_univ o trivial zU hb.differentiableOn (differentiableOn_const 0) e s trivial)).elim
  · exact fun s hs => sub_eq_zero.1 (e s hs)

theorem mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : ∃ s, f s ≠ 0) (g0 : ∃ s, g s ≠ 0) : ∃ s, f s * g s ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := g0
  exact hs (cancel isOpen_univ convex_univ (z := 0) trivial hf f0 hg.differentiableOn (differentiableOn_const 0) (fun s _ => by rw [h, mul_zero]) s trivial)

theorem cross {a b g P Q i₁ i₂ j₁ j₂ : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (b0 : ∃ s, b s ≠ 0) (hg : Differentiable ℂ g)
    (h1 : Differentiable ℂ i₁) (h2 : Differentiable ℂ i₂) (k1 : Differentiable ℂ j₁) (k2 : Differentiable ℂ j₂)
    (hP : DifferentiableOn ℂ P {s | 0 < s.re}) (hQ : DifferentiableOn ℂ Q {s | s.re < 1})
    (e1 : ∀ s : ℂ, σ < s.re → a s * i₂ s = b s * i₁ s * P s) (e2 : ∀ s : ℂ, s.re < -σ → a s * g s * j₂ s = b s * j₁ s * Q s) (s : ℂ) (s0 : 0 < s.re) (s1 : s.re < 1) :
    g s * P s * i₁ s * j₂ s = j₁ s * i₂ s * Q s := by
  have E1 := ident (oGt 0) (convex_halfSpace_re_gt 0) (oGt σ) (z := σ + 1) (by simp; linarith) (by simp) (ha.mul h2).differentiableOn ((hb.mul h1).differentiableOn.mul hP) e1
  have E2 := ident (oLt 1) (convex_halfSpace_re_lt 1) (oLt (-σ)) (z := -σ - 1) (by simp; linarith) (by simp) ((ha.mul hg).mul k2).differentiableOn ((hb.mul k1).differentiableOn.mul hQ) e2
  refine cancel ((oGt 0).inter (oLt 1)) ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)) (z := s) ⟨s0, s1⟩ hb b0
    (f := fun s => g s * P s * i₁ s * j₂ s) (g := fun s => j₁ s * i₂ s * Q s)
    (((hg.differentiableOn.mul (hP.mono Set.inter_subset_left)).mul h1.differentiableOn).mul k2.differentiableOn) ((k1.mul h2).differentiableOn.mul (hQ.mono Set.inter_subset_right))
    (fun z hz => ?_) s ⟨s0, s1⟩
  have u := E1 z hz.1
  have w := E2 z hz.2
  simp only [Pi.mul_apply] at u w
  linear_combination i₂ z * w - g z * j₂ z * u

theorem invGammaFactor_eq_zero_iff {μ : Multiset ℂ} {s : ℂ} : ig μ s = 0 ↔ ∃ x ∈ μ, ∃ j : ℕ, s + x = -(2 * j) := by
  simp [ig, Multiset.prod_eq_zero_iff, Gammaℝ_eq_zero_iff]

theorem invGammaFactor_add (μ ν : Multiset ℂ) (s : ℂ) : ig (μ + ν) s = ig μ s * ig ν s := by simp [ig]

theorem disj {μ ν : Multiset ℂ} (d : ∀ x ∈ μ, x ∉ ν) (h0 : ∀ x ∈ μ + ν, 0 ≤ x.re) (h : ∀ s : ℂ, s.re < 1 → (ig μ s = 0 ↔ ig ν s = 0)) : μ + ν = 0 := by
  by_contra n
  obtain ⟨x, hx, hm⟩ := (μ + ν).toFinset.exists_min_image re (Multiset.toFinset_nonempty.2 n)
  simp only [Multiset.mem_toFinset] at hx hm
  have e := h (-x) (by have := h0 x hx; simp; linarith)
  have k : ∀ y ∈ μ + ν, ∀ j : ℕ, -x + y = -(2 * j) → y = x := fun y hy j e => by
    have e' := congrArg re e
    have := hm y hy
    simp at e'
    obtain rfl : j = 0 := by
      have : (j : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this j.cast_nonneg
    linear_combination e + (by simp : (-(2 * ((0 : ℕ) : ℂ))) = 0)
  rcases Multiset.mem_add.1 hx with hx | hx
  · obtain ⟨y, hy, j, e⟩ := invGammaFactor_eq_zero_iff.1 (e.1 (invGammaFactor_eq_zero_iff.2 ⟨x, hx, 0, by simp⟩))
    exact d x hx (k y (Multiset.mem_add.2 (.inr hy)) j e ▸ hy)
  · obtain ⟨y, hy, j, e⟩ := invGammaFactor_eq_zero_iff.1 (e.2 (invGammaFactor_eq_zero_iff.2 ⟨x, hx, 0, by simp⟩))
    exact d x (k y (Multiset.mem_add.2 (.inl hy)) j e ▸ hy) hx

theorem shifts {μ ν : Multiset ℂ} (hμ : ∀ x ∈ μ, 0 ≤ x.re) (hν : ∀ x ∈ ν, 0 ≤ x.re) {g P Q : ℂ → ℂ} (hg : Differentiable ℂ g) (g0 : ∀ s, g s ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (P0 : ∀ s : ℂ, 0 < s.re → P s ≠ 0) (pP : ∀ (j : ℕ) s, 0 < s.re → s.re < 1 → P (s + j * τ * I) = P s ∧ Q (s + j * τ * I) = Q s)
    (e : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s * P s * ig μ s * st (ig ν) s = st (ig μ) s * ig ν s * Q s) : μ = ν := by
  have dμ := invGammaProd_differentiable μ
  have dν := invGammaProd_differentiable ν
  have sμ := st_diff dμ
  have sν := st_diff dν
  have m1 : μ ∩ ν + (μ - ν) = μ := by rw [add_comm, Multiset.sub_add_inter]
  have m2 : μ ∩ ν + (ν - μ) = ν := by rw [add_comm, Multiset.inter_comm, Multiset.sub_add_inter]
  have key (j : ℕ) : ∀ s ∈ Set.univ, ig (μ - ν) s * (g s * st (ig ν) s * st (ig μ) (s + j * τ * I) * ig ν (s + j * τ * I)) =
      ig (ν - μ) s * (g (s + j * τ * I) * st (ig ν) (s + j * τ * I) * st (ig μ) s * ig μ (s + j * τ * I)) := by
    have d1 := invGammaProd_differentiable (μ - ν)
    have d2 := invGammaProd_differentiable (ν - μ)
    refine ident isOpen_univ convex_univ ((oGt 0).inter (oLt 1)) (z := 1 / 2) trivial ⟨by simp, by norm_num⟩ (Differentiable.differentiableOn (by fun_prop)) (Differentiable.differentiableOn (by fun_prop)) fun s hs => ?_
    have e1 := e s hs.1 hs.2
    have e2 := e (s + j * τ * I) (by simpa using hs.1) (by simpa using hs.2)
    rw [(pP j s hs.1 hs.2).1, (pP j s hs.1 hs.2).2] at e2
    have a1 := invGammaFactor_add (μ ∩ ν) (μ - ν) s
    have a2 := invGammaFactor_add (μ ∩ ν) (ν - μ) s
    rw [m1] at a1; rw [m2] at a2
    rw [a1, a2] at e1
    apply mul_left_cancel₀ (mul_ne_zero (P0 s hs.1) (invGammaProd_ne_zero_of_re_pos (μ ∩ ν) (fun x hx => hμ x (Multiset.mem_inter.1 hx).1) s hs.1))
    linear_combination st (ig μ) (s + j * τ * I) * ig ν (s + j * τ * I) * e1 - ig (μ ∩ ν) s * ig (ν - μ) s * st (ig μ) s * e2
  have z : (μ - ν) + (ν - μ) = 0 := by
    refine disj (fun x h1 h2 => ?_) (fun x hx => ?_) fun s hs => ?_
    · rw [← Multiset.one_le_count_iff_mem, Multiset.count_sub] at h1 h2; omega
    · exact (Multiset.mem_add.1 hx).elim (fun h => hμ x (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)) fun h => hν x (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ x ∈ (μ + ν).toFinset, -(s + x).im < j * τ := ((eventually_all_finset _).2 fun x _ =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const hτ).eventually_gt_atTop _).exists
    have n : ig (μ + ν) (s + j * τ * I) ≠ 0 := fun h => by
      obtain ⟨x, hx, i, h⟩ := invGammaFactor_eq_zero_iff.1 h
      have := hj x (Multiset.mem_toFinset.2 hx)
      have h := congrArg im h
      simp at h this; linarith
    rw [invGammaFactor_add, mul_ne_zero_iff] at n
    have hs' : (s + j * τ * I).re < 1 := by simpa using hs
    have n1 := mul_ne_zero (mul_ne_zero (mul_ne_zero (g0 s) (st_ne (invGammaProd_ne_zero_of_re_pos ν hν) s hs)) (st_ne (invGammaProd_ne_zero_of_re_pos μ hμ) _ hs')) n.2
    have n2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (g0 (s + j * τ * I)) (st_ne (invGammaProd_ne_zero_of_re_pos ν hν) _ hs')) (st_ne (invGammaProd_ne_zero_of_re_pos μ hμ) _ hs)) n.1
    rw [← mul_eq_zero_iff_right n1, key j s trivial, mul_eq_zero_iff_right n2]
  rw [add_eq_zero] at z
  rw [← m1, z.1, ← z.2, m2]

open NumberField RamanujanSelberg
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem residueCardCpow_ne (s : ℂ) : qs v s ≠ 0 := G.pow_ne (one_pos.trans one_lt_q) _
theorem differentiable_residueCardCpow : Differentiable ℂ (qs v) := differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.2 (one_pos.trans one_lt_q).ne'))
theorem norm_residueCardCpow (s : ℂ) : ‖qs v s‖ = q v ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos (one_pos.trans one_lt_q) _
theorem qs_periodic (j : ℤ) (s : ℂ) : qs v (s + j * (2 * Real.pi / Real.log (q v) : ℝ) * I) = qs v s := by
  have q0 : 0 < q v := one_pos.trans one_lt_q
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos one_lt_q).ne'
  rw [qs, qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 q0.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 q0.ne'), ← ofReal_log q0.le, exp_eq_exp_iff_exists_int]
  refine ⟨-j, ?_⟩
  rw [ofReal_div]
  push_cast
  field_simp
  ring

theorem series_diff {a : ℤ → ℂ} {F : ℂ → ℂ} (h : ∀ s : ℂ, 0 < s.re → HasSum (fun k => a k * qs v s ^ k) (F s)) : DifferentiableOn ℂ F {s | 0 < s.re} := fun s (hs : 0 < s.re) => by
  have q0 : 0 < q v := one_pos.trans one_lt_q
  have u1 := (h (s.re / 2 : ℝ) (by simpa using hs)).summable.norm
  have u2 := (h (s.re + 1 : ℝ) (by simp; linarith)).summable.norm
  have o := (oGt (s.re / 2)).inter (oLt (s.re + 1))
  have d := differentiableOn_tsum_of_summable_norm (F := fun k s => a k * qs v s ^ k) (u1.add u2) (fun k => ((differentiable_residueCardCpow.zpow (.inl residueCardCpow_ne)).const_mul _).differentiableOn) o fun k w hw => by
    simp only [norm_mul, norm_zpow, norm_residueCardCpow, ofReal_re, ← mul_add, _root_.norm_zpow, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : s.re / 2 < w.re := hw.1
    have h2 : w.re < s.re + 1 := hw.2
    rcases le_total (0 : ℝ) k with k0 | k0
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le one_lt_q.le (by nlinarith)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le one_lt_q.le (by nlinarith))
  have m := o.mem_nhds (x := s) ⟨show s.re / 2 < s.re by linarith, show s.re < s.re + 1 by linarith⟩
  refine ((d.differentiableAt m).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(oGt 0).mem_nhds hs] with w hw using (h w hw).tsum_eq.symm

end GeneralLinearForms.Pairs.Equation
