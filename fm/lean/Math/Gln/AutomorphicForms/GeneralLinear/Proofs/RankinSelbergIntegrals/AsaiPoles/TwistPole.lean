import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.MultisetShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

variable {K : Type} [Field K] [NumberField K]

theorem euler_pole {S : Finset (Pl K)} {E : Pl K → ℂ → ℂ} {H G : ℂ → ℂ} {u : ℝ} {m : ℕ}
    (hH : AnalyticOnNhd ℂ H {s | 1 ≤ s.re}) (hH1 : H 1 ≠ 0) (hE : IsEuler S E fun s => H s / (s - 1))
    (hG : AnalyticOnNhd ℂ G {s | 1 ≤ s.re}) (hE' : IsEuler S E fun s => G s / (s - 1 - u * I) ^ m) :
    u = 0 ∧ 1 ≤ m := by
  have heq : ∀ s : ℂ, 2 < s.re → H s * (s - 1 - u * I) ^ m = G s * (s - 1) := by
    intro s hs
    have h := (hE s hs).unique (hE' s hs)
    have h1 : s - 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have h2 : (s - 1 - u * I) ^ m ≠ 0 := pow_ne_zero _ fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    field_simp at h
    linear_combination h
  have hU : IsPreconnected {s : ℂ | 1 ≤ s.re} := (convex_halfSpace_re_ge (r := 1)).isPreconnected
  have hf1 : AnalyticOnNhd ℂ (fun s => H s * (s - 1 - u * I) ^ m) {s | 1 ≤ s.re} :=
    fun s hs => (hH s hs).mul (by fun_prop)
  have hf2 : AnalyticOnNhd ℂ (fun s => G s * (s - 1)) {s | 1 ≤ s.re} :=
    fun s hs => (hG s hs).mul (by fun_prop)
  have h3 : (3 : ℂ) ∈ {s : ℂ | 1 ≤ s.re} := by norm_num
  have hev : (fun s => H s * (s - 1 - u * I) ^ m) =ᶠ[nhds (3 : ℂ)] fun s => G s * (s - 1) := by
    have ho : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by norm_num
    filter_upwards [ho.mem_nhds hm] with s hs using heq s hs
  have hon := hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hU h3 hev
  have h1 := hon (show (1 : ℂ) ∈ {s : ℂ | 1 ≤ s.re} by simp)
  simp only [sub_self, mul_zero, zero_sub] at h1
  have hp : (-(u * I)) ^ m = 0 := (mul_eq_zero.1 h1).resolve_left hH1
  have hm0 : m ≠ 0 := by rintro rfl; simp at hp
  have hz := pow_eq_zero_iff hm0 |>.1 hp
  refine ⟨?_, Nat.one_le_iff_ne_zero.2 hm0⟩
  have := congrArg Complex.im hz
  simpa using this

theorem tw_inj (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hapi : satakeSystemTheory.CuspClosureRules K) (S : Finset (Pl K)) (A : Sys K) (hA : satakeSystemTheory.Cusp S A) (u u' : ℝ)
    (h : ∀ w ∉ S, tw A (fun w => qs w (u * I)) w = tw A (fun w => qs w (u' * I)) w) : u = u' := by
  obtain ⟨n, hn, hc⟩ := hapi.card S A hA
  have key : ∀ w ∉ S, qs w ((((n : ℝ) * (u - u') : ℝ) : ℂ) * I) = 1 := by
    intro w hw
    have e := congrArg Multiset.prod (h w hw)
    simp only [tw, prod_map_mul_const, hc w hw] at e
    have hp : (A w).prod ≠ 0 := by
      intro h0; have := (hapi.nrm S A hA w hw).1; rw [h0, norm_zero] at this; exact zero_ne_one this
    have e2 := mul_left_cancel₀ hp e
    rw [← qs_nat_mul_eq_pow, ← qs_nat_mul_eq_pow] at e2
    have e3 := normCpow_add hq1 w ((n : ℂ) * (u * I) - (n : ℂ) * (u' * I)) ((n : ℂ) * (u' * I))
    rw [sub_add_cancel, e2] at e3
    have e4 : qs w ((n : ℂ) * (u * I) - (n : ℂ) * (u' * I)) = 1 := by
      have hne := normCpow_ne_zero hq1 w ((n : ℂ) * (u' * I))
      exact mul_right_cancel₀ hne (e3.symm.trans (one_mul _).symm)
    rw [← e4]; congr 1; push_cast; ring
  have h0 := (hq1 K).2.2 S _ key
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := (mul_eq_zero.1 h0).resolve_left hn'
  linarith

theorem map_conj_map_mul (x : Multiset ℂ) (c : ℂ) : (x.map (· * c)).map conj = (x.map conj).map (· * conj c) := by
  simp only [Multiset.map_map, Function.comp_def, map_mul]

theorem shift_euler (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (S : Finset (Pl K)) (A B : Sys K) (u : ℝ)
    (hB : EqOff S B (tw A fun w => qs w (u * I))) (L : ℂ → ℂ)
    (hE : IsEuler S (fun v => eulerFactorPolynomial (ten (A v) (SatakeSystemBackground.cj B v))) L) :
    IsEuler S (fun v => eulerFactorPolynomial (ten (A v) (SatakeSystemBackground.cj A v))) fun s => L (s + u * I) := by
  intro s hs
  have h := hE (s + u * I) (by simpa using hs)
  have e : ∀ v ∉ S, eulerFactorPolynomial (ten (A v) (SatakeSystemBackground.cj B v)) (qs v (s + u * I)) = eulerFactorPolynomial (ten (A v) (SatakeSystemBackground.cj A v)) (qs v s) := by
    intro v hv
    show eulerFactorPolynomial (ten (A v) ((B v).map conj)) _ = eulerFactorPolynomial (ten (A v) ((A v).map conj)) _
    rw [hB v hv]
    show eulerFactorPolynomial (ten (A v) (((A v).map (· * qs v (u * I))).map conj)) _ = _
    rw [map_conj_map_mul, tensor_map_mul_right₃, eul_map_mul, conj_normCpow_mul_normCpow_add hq1]
  show HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (A v.1) (SatakeSystemBackground.cj A v.1)) (qs v.1 s))⁻¹) (L (s + u * I))
  have hf : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (A v.1) (SatakeSystemBackground.cj A v.1)) (qs v.1 s))⁻¹) =
      fun v => (eulerFactorPolynomial (ten (A v.1) (SatakeSystemBackground.cj B v.1)) (qs v.1 (s + u * I)))⁻¹ := by
    funext v; rw [e v.1 v.2]
  rw [hf]; exact h

theorem analyticAt_of_differentiableOn_re_pos₂ {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (s : ℂ) (hs : 0 < s.re) : AnalyticAt ℂ H s :=
  hH.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

theorem pole (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hok : satakeSystemTheory.Ok) (S : Finset (Pl K)) (A B : Sys K) (hA : satakeSystemTheory.Cusp S A) (u : ℝ)
    (hB : EqOff S B (tw A fun w => qs w (u * I))) (H : ℂ → ℂ) (u' : ℝ) (m : ℕ)
    (hH : DifferentiableOn ℂ H {s | 0 < s.re})
    (hE : IsEuler S (fun v => eulerFactorPolynomial (ten (A v) (SatakeSystemBackground.cj B v))) fun s => H s / (s - 1 - u' * I) ^ m)
    (hor : (m = 1 ∧ EqOff S B (SatakeSystemBackground.tw A fun v => qs v (u' * I))) ∨ (m = 0 ∧ ¬ EqOff S A B)) : m = 1 ∧ u' = u := by
  have hapi := hok.api K
  rcases hor with ⟨hm, hB'⟩ | ⟨hm, -⟩
  · refine ⟨hm, (tw_inj hq1 hapi S A hA u u' fun w hw => ?_).symm⟩
    rw [← hB w hw, ← hB' w hw]
  · exfalso
    subst hm
    obtain ⟨H₄, u₄, m₄, hH₄, hH₄0, hE₄, hor₄⟩ := hok.g3 K S A A hA hA
    rcases hor₄ with ⟨hm₄, hA₄⟩ | ⟨_, hne⟩
    · subst hm₄
      have hu₄ : (0 : ℝ) = u₄ := tw_inj hq1 hapi S A hA 0 u₄ fun w hw => by
        rw [← hA₄ w hw]; simp [tw, qs]
      subst hu₄
      have hE0 := shift_euler hq1 S A B u hB _ hE
      have f1 : (fun s : ℂ => H₄ s / (s - 1 - ((0 : ℝ) : ℂ) * I) ^ 1) = fun s => H₄ s / (s - 1) := by
        funext s; simp
      have f2 : (fun s : ℂ => (fun s : ℂ => H s / (s - 1 - u' * I) ^ 0) (s + u * I)) =
          fun s => (fun s : ℂ => H (s + u * I)) s / (s - 1 - ((0 : ℝ) : ℂ) * I) ^ 0 := by
        funext s; simp
      rw [f1] at hE₄
      rw [f2] at hE0
      have hp := euler_pole (H := H₄) (G := fun s => H (s + u * I)) (u := 0) (m := 0)
        (fun s hs => analyticAt_of_differentiableOn_re_pos₂ hH₄ s (by simp at hs; linarith)) (hH₄0 1 (by simp)) hE₄
        (fun s hs => AnalyticAt.comp (g := H) (f := fun s : ℂ => s + u * I) (x := s)
          (analyticAt_of_differentiableOn_re_pos₂ hH (s + u * I) (by simp at hs ⊢; linarith)) (by fun_prop)) hE0
      exact absurd hp.2 (by norm_num)
    · exact hne fun v _ => rfl
end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
