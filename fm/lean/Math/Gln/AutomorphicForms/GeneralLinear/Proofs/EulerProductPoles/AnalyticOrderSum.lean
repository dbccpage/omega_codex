import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.AnalyticOrderLemmas

open Filter Complex Set Metric
open scoped Topology Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃

theorem cast_multiset_map_sum_int {ι : Type*} (m : Multiset ι) (f : ι → ℕ) :
    (((m.map f).sum : ℕ) : ℤ) = (m.map fun i => (f i : ℤ)).sum := by
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  rfl

theorem key {ι : Type*} (m : Multiset ι) (y : ι → ℝ) (Hx : ι → ℂ → ℂ) (ux : ι → ℝ) (mx : ι → ℕ)
    (Hab : ℂ → ℂ) (u : ℝ) (M : ℕ) (hy : ∀ i ∈ m, |y i| < 1 / 2)
    (hHx : ∀ i ∈ m, DifferentiableOn ℂ (Hx i) {s | 0 < s.re} ∧ ∀ s : ℂ, 1 ≤ s.re → Hx i s ≠ 0)
    (hHab : DifferentiableOn ℂ Hab {s | 0 < s.re}) (hHabne : ∀ s : ℂ, 1 ≤ s.re → Hab s ≠ 0)
    (heq : ∀ s : ℂ, 3 < s.re → Hab s / (s - 1 - u * I) ^ M =
      (m.map fun i => Hx i (s - y i) / (s - y i - 1 - ux i * I) ^ mx i).prod)
    (w : ℝ) (hw : -1 / 2 < w) :
    (m.map fun i => (mx i : ℤ) * (if w - y i = 0 ∧ ux i = 0 then 1 else 0) -
      (analyticOrderNatAt (Hx i) (1 + ((w - y i : ℝ) : ℂ)) : ℤ)).sum =
      (M : ℤ) * (if w - 0 = 0 ∧ u = 0 then 1 else 0) - (analyticOrderNatAt Hab (1 + (w : ℂ)) : ℤ) := by
  have hre2 : (1 : ℝ) ≤ (2 : ℂ).re := by norm_num
  have hAb := ne_top_half hHab 2 (by norm_num) (hHabne 2 hre2)
  have hAx : ∀ i ∈ m, ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => Hx i (s - y i)) z ∧
      analyticOrderAt (fun s => Hx i (s - y i)) z ≠ ⊤ := by
    intro i hi z hz
    have hyi := (abs_lt.mp (hy i hi)).2
    have hz' : 0 < (z - y i).re := by simp; linarith
    have h := ne_top_half (hHx i hi).1 2 (by norm_num) ((hHx i hi).2 2 hre2) (z - y i) hz'
    refine ⟨AnalyticAt.comp (f := fun s : ℂ => s - y i) (x := z) h.1 (by fun_prop), ?_⟩
    rw [ord_shift]
    exact h.2
  set c : ι → ℂ := fun i => 1 + (y i : ℂ) + (ux i : ℂ) * I with hc
  set c₀ : ℂ := 1 + ((0 : ℝ) : ℂ) + (u : ℂ) * I with hc₀
  set F : ℂ → ℂ := fun s => Hab s * (m.map fun i => (s - c i) ^ mx i).prod with hF
  set G : ℂ → ℂ := fun s => (s - c₀) ^ M * (m.map fun i => Hx i (s - y i)).prod with hG
  have ho3 : IsOpen {s : ℂ | 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hoU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFan : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ F z := by
    intro z hz
    have hp := ord_prod m (fun i s => (s - c i) ^ mx i) z
      (fun i _ => ⟨(mono_ord (c i) z (mx i)).1, (mono_ord (c i) z (mx i)).2.1⟩)
    exact (hAb z (by linarith)).1.mul hp.1
  have hGan : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ G z := by
    intro z hz
    have hp := ord_prod m (fun i s => Hx i (s - y i)) z (fun i hi => hAx i hi z hz)
    exact (mono_ord c₀ z M).1.mul hp.1
  have heqS : ∀ s : ℂ, 3 < s.re → F s = G s := by
    intro s hs
    have h1 := heq s hs
    have hD : (s - 1 - u * I) ^ M ≠ 0 := pow_ne_zero _ (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
    have hE : (m.map fun i => (s - c i) ^ mx i).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h0
      obtain ⟨i, hi, h0⟩ := Multiset.mem_map.1 h0
      have hyi := (abs_lt.mp (hy i hi)).2
      apply pow_ne_zero _ _ h0
      intro h; have := congrArg Complex.re h; simp [hc] at this; linarith
    have e2 : (m.map fun i => Hx i (s - y i) / (s - y i - 1 - ux i * I) ^ mx i) =
        (m.map fun i => Hx i (s - y i) / (s - c i) ^ mx i) :=
      Multiset.map_congr rfl (fun i _ => by rw [show s - y i - 1 - ux i * I = s - c i by simp only [hc]; ring])
    rw [e2, Multiset.prod_map_div, div_eq_div_iff hD hE] at h1
    have e3 : s - c₀ = s - 1 - u * I := by simp only [hc₀]; push_cast; ring
    show Hab s * (m.map fun i => (s - c i) ^ mx i).prod = (s - c₀) ^ M * (m.map fun i => Hx i (s - y i)).prod
    rw [e3]
    linear_combination h1
  have hev4 : F =ᶠ[𝓝 (4 : ℂ)] G := by
    filter_upwards [ho3.mem_nhds (by show (3 : ℝ) < (4 : ℂ).re; norm_num)] with s hs
    exact heqS s hs
  have hEqOn : EqOn F G {s : ℂ | 1 / 2 < s.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => hFan z hz) (fun z hz => hGan z hz)
      (convex_halfSpace_re_gt (1 / 2)).isPreconnected (by show (1 / 2 : ℝ) < (4 : ℂ).re; norm_num) hev4
  set s₀ : ℂ := 1 + (w : ℂ) with hs₀def
  have hs₀ : 1 / 2 < s₀.re := by simp [hs₀def]; linarith
  have hev0 : F =ᶠ[𝓝 s₀] G := by
    filter_upwards [hoU.mem_nhds hs₀] with s hs
    exact hEqOn hs
  have hordEq : analyticOrderNatAt F s₀ = analyticOrderNatAt G s₀ := by
    unfold analyticOrderNatAt; rw [analyticOrderAt_congr hev0]
  have hFord : analyticOrderNatAt F s₀ =
      analyticOrderNatAt Hab s₀ + (m.map fun i => if s₀ = c i then mx i else 0).sum := by
    have hp := ord_prod m (fun i s => (s - c i) ^ mx i) s₀
      (fun i _ => ⟨(mono_ord (c i) s₀ (mx i)).1, (mono_ord (c i) s₀ (mx i)).2.1⟩)
    beta_reduce at hp
    have e : F = Hab * (fun s => (m.map fun i => (s - c i) ^ mx i).prod) := rfl
    rw [e, analyticOrderNatAt_mul (hAb s₀ (by linarith)).1 hp.1 (hAb s₀ (by linarith)).2 hp.2.1, hp.2.2]
    congr 1
    exact congrArg Multiset.sum (Multiset.map_congr rfl (fun i _ => (mono_ord (c i) s₀ (mx i)).2.2))
  have hGord : analyticOrderNatAt G s₀ =
      (if s₀ = c₀ then M else 0) + (m.map fun i => analyticOrderNatAt (Hx i) (s₀ - y i)).sum := by
    have hp := ord_prod m (fun i s => Hx i (s - y i)) s₀ (fun i hi => hAx i hi s₀ hs₀)
    beta_reduce at hp
    have e : G = (fun s => (s - c₀) ^ M) * (fun s => (m.map fun i => Hx i (s - y i)).prod) := rfl
    rw [e, analyticOrderNatAt_mul (mono_ord c₀ s₀ M).1 hp.1 (mono_ord c₀ s₀ M).2.1 hp.2.1, hp.2.2,
      (mono_ord c₀ s₀ M).2.2]
    congr 1
    exact congrArg Multiset.sum (Multiset.map_congr rfl (fun i _ => by unfold analyticOrderNatAt; rw [ord_shift]))
  have t1 : (m.map fun i => (mx i : ℤ) * (if w - y i = 0 ∧ ux i = 0 then 1 else 0)).sum =
      (((m.map fun i => if s₀ = c i then mx i else 0).sum : ℕ) : ℤ) := by
    rw [cast_multiset_map_sum_int]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    by_cases hP : w - y i = 0 ∧ ux i = 0
    · have hQ : s₀ = c i := (eqc w (y i) (ux i)).2 hP
      rw [if_pos hP, if_pos hQ]; simp
    · have hQ : ¬ s₀ = c i := fun h => hP ((eqc w (y i) (ux i)).1 h)
      rw [if_neg hP, if_neg hQ]; simp
  have t2 : (m.map fun i => (analyticOrderNatAt (Hx i) (1 + ((w - y i : ℝ) : ℂ)) : ℤ)).sum =
      (((m.map fun i => analyticOrderNatAt (Hx i) (s₀ - y i)).sum : ℕ) : ℤ) := by
    rw [cast_multiset_map_sum_int]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    rw [show (1 : ℂ) + ((w - y i : ℝ) : ℂ) = s₀ - y i by rw [hs₀def]; push_cast; ring]
  have t3 : (M : ℤ) * (if w - 0 = 0 ∧ u = 0 then 1 else 0) = ((if s₀ = c₀ then M else 0 : ℕ) : ℤ) := by
    by_cases hP : w - 0 = 0 ∧ u = 0
    · have hQ : s₀ = c₀ := (eqc w 0 u).2 hP
      rw [if_pos hP, if_pos hQ]; simp
    · have hQ : ¬ s₀ = c₀ := fun h => hP ((eqc w 0 u).1 h)
      rw [if_neg hP, if_neg hQ]; simp
  rw [Multiset.sum_map_sub, t1, t2, t3]
  have h := hFord.symm.trans (hordEq.trans hGord)
  omega

end GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃
