import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

open Filter Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.Arcs (pol)

theorem pol_cons (b : ℂ) (β : Multiset ℂ) (X : ℂ) : pol (b ::ₘ β) X = (1 - b * X) * pol β X := by simp [pol]
theorem pol_diff (β : Multiset ℂ) : Differentiable ℂ (pol β) := by
  induction β using Multiset.induction_on with
  | empty => exact differentiable_const (1 : ℂ)
  | cons b β h => rw [funext (pol_cons b β)]; fun_prop
theorem pol_root {β : Multiset ℂ} {X : ℂ} (h : pol β X = 0) : ∃ b ∈ β, b * X = 1 := by
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  exact ⟨b, hb, (sub_eq_zero.1 e).symm⟩
theorem pol_lim (β : Multiset ℂ) : Tendsto (pol β) (𝓝[≠] 0) (𝓝 1) :=
  ((pol_diff β).continuous.tendsto' 0 1 (by simp [pol])).mono_left nhdsWithin_le_nhds
theorem inv_lim {q : ℝ} (hq : 0 < q) : Tendsto (fun X : ℂ => (q * X)⁻¹) (cocompact ℂ) (𝓝[≠] 0) :=
  (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded').comp (tendsto_cocompact_mul_left₀ (by exact_mod_cast hq.ne'))

theorem ident {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (h : f =ᶠ[𝓝[≠] 0] g ∨ f =ᶠ[cocompact ℂ] g) : ∀ X ≠ 0, f X = g X := by
  obtain ⟨X, hX, h⟩ : ∃ X ∈ ({0}ᶜ : Set ℂ), f =ᶠ[𝓝 X] g := by
    rcases h with h | h
    · obtain ⟨U, hU, h0, h⟩ := mem_nhdsWithin.1 h
      obtain ⟨X, hX⟩ := nonempty_of_mem (inter_mem_nhdsWithin {0}ᶜ (hU.mem_nhds h0))
      exact ⟨X, hX.1, mem_of_superset ((hU.inter isOpen_compl_singleton).mem_nhds hX.symm) h⟩
    · obtain ⟨K, hK, h⟩ := mem_cocompact.1 h
      obtain ⟨X, hX⟩ := nonempty_of_mem (inter_mem (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact hK.compl_mem_cocompact)
      exact ⟨X, hX.1, mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hX.2) h⟩
  exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected hX h

theorem expo {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L {0}ᶜ) {β : Multiset ℂ} {q : ℝ} (hq : 0 < q) (hβ : ∀ b ∈ β, ‖b‖ ^ 2 < q) {A B z z' : ℂ} {e : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hz : z ≠ 0) (h0 : ∀ᶠ X in 𝓝[≠] 0, L X * (1 - z * X) = A * pol β X)
    (h1 : ∀ᶠ X in cocompact ℂ, L X * (1 - z' * (q * X)⁻¹) = B * X ^ e * pol (β.map conj) (q * X)⁻¹) : e = 0 := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have di : DifferentiableOn ℂ (fun X : ℂ => (q * X)⁻¹) {0}ᶜ := .inv (by fun_prop) fun X hX => mul_ne_zero q0 hX
  have k0 := ident (hL.mul (by fun_prop)) ((pol_diff β).const_mul A).differentiableOn (.inl h0) z⁻¹ (inv_ne_zero hz)
  have k1 := ident (hL.mul ((di.const_mul z').const_sub 1))
    (((differentiableOn_zpow e _ (.inl (by simp))).const_mul B).mul ((pol_diff _).comp_differentiableOn di)) (.inr h1)
  simp only [Pi.mul_apply, Function.comp] at k0 k1
  rw [mul_inv_cancel₀ hz, sub_self, mul_zero] at k0
  obtain ⟨b, hb, e1⟩ := pol_root ((mul_eq_zero.1 k0.symm).resolve_left hA)
  obtain rfl : b = z := (mul_inv_eq_one₀ hz).1 e1
  obtain ⟨γ, rfl⟩ := Multiset.exists_cons_of_mem hb
  have k2 : ∀ X ≠ 0, L X = A * pol γ X := by
    refine ident hL ((pol_diff γ).const_mul A).differentiableOn (.inl ?_)
    filter_upwards [h0, (pol_lim {b}).eventually_ne one_ne_zero] with X h hX
    refine mul_right_cancel₀ (b := 1 - b * X) (by simpa [pol] using hX) (h.trans ?_)
    rw [pol_cons]; ring
  have k3 : ∀ a ∈ γ, a = 0 := fun a ha => by
    by_contra a0
    have h := k1 a⁻¹ (inv_ne_zero a0)
    rw [k2 _ (inv_ne_zero a0), show pol γ a⁻¹ = 0 from Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, by simp [a0]⟩), mul_zero, zero_mul] at h
    obtain ⟨_, hd, e2⟩ := pol_root ((mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero hB (zpow_ne_zero _ (inv_ne_zero a0))))
    obtain ⟨d, hd', rfl⟩ := Multiset.mem_map.1 hd
    have e3 : ‖d‖ * ‖a‖ = q := by
      have : conj d * a = q := by field_simp at e2; exact e2
      simpa [abs_of_pos hq] using congrArg norm this
    nlinarith [hβ d hd', hβ a (Multiset.mem_cons_of_mem ha), sq_nonneg (‖d‖ - ‖a‖)]
  have k4 (X : ℂ) : pol γ X = 1 := Multiset.prod_eq_one fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy; simp [k3 a ha]
  have p := (pol_lim ((b ::ₘ γ).map conj)).comp (inv_lim hq)
  have k5 : Tendsto (fun X : ℂ => B * X ^ e) (cocompact ℂ) (𝓝 (A * 1 / 1)) := by
    refine ((((pol_lim {z'}).comp (inv_lim hq)).const_mul A).div p one_ne_zero).congr' ?_
    filter_upwards [p.eventually_ne one_ne_zero, (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with X hX X0
    refine (div_eq_iff hX).2 (.trans ?_ (k1 X X0))
    rw [k2 X X0, k4]; simp [pol]
  have k6 := tendsto_nhds_unique ((k5.comp (tendsto_cocompact_mul_left₀ two_ne_zero)).congr fun X => by simp only [Function.comp, mul_zpow]; ring)
    (k5.const_mul (2 ^ e))
  have k7 : (2 : ℝ) ^ e = 1 := by simpa using congrArg norm ((mul_eq_right₀ (by simpa using hA)).1 k6.symm)
  exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 k7

theorem const {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L {0}ᶜ) {A B : ℂ} (h0 : Tendsto L (𝓝[≠] 0) (𝓝 A)) (h1 : Tendsto L (cocompact ℂ) (𝓝 B)) : A = B := by
  have d : Differentiable ℂ (Function.update L 0 A) := differentiableOn_univ.1 <|
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).1 ⟨(hL.congr fun X hX => Function.update_of_ne hX ..).mono fun _ h => h.2,
      continuousAt_update_same.2 h0⟩
  simpa using d.apply_eq_of_tendsto_cocompact 0 (h1.congr' <| by
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with X hX using (Function.update_of_ne hX ..).symm)

theorem functional {G : Type} [Group G] (P : G) {n : ℕ} (hn : 1 ≤ n) {φ : G → ℂ} (h0 : φ ≠ 0) : ∃ (l : (G → ℂ) →ₗ[ℂ] ℂ) (ω : ℂ), ω ≠ 0 ∧ l φ ≠ 0 ∧
    ∀ f : G → ℂ, (∀ g, f (g * P ^ n) = f g) → l (fun g => f (g * P)) = ω⁻¹ * l f ∧ l (fun g => f (g * P⁻¹)) = ω * l f := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨ω, hω, h⟩ : ∃ ω ∈ Polynomial.nthRootsFinset n (1 : ℂ), (∑ j : Fin n, Polynomial.C (φ (g * P ^ j.1)) * Polynomial.X ^ j.1).eval ω ≠ 0 := by
    by_contra! h
    have := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _
      (by rw [(Complex.isPrimitiveRoot_exp n (by omega)).card_nthRootsFinset]; exact Polynomial.degree_sum_fin_lt _) h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hg (by simpa [Polynomial.eval_finsetSum, Fin.sum_univ_succ] using congrArg (Polynomial.eval 0) this)
  rw [Polynomial.mem_nthRootsFinset hn] at hω
  have ω0 : ω ≠ 0 := fun e => by simp [e, zero_pow (show n ≠ 0 by omega)] at hω
  have key (f : G → ℂ) (hf : f (g * P ^ n) = f g) : ω * ∑ j ∈ Finset.range n, ω ^ j * f (g * P ^ j * P) = ∑ j ∈ Finset.range n, ω ^ j * f (g * P ^ j) := by
    have := (Finset.sum_range_succ' (fun j => ω ^ j * f (g * P ^ j)) n).symm.trans (Finset.sum_range_succ _ n)
    rw [hω, hf, pow_zero, pow_zero, mul_one, add_left_inj] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ P, mul_assoc g]; ring
  refine ⟨∑ j ∈ Finset.range n, ω ^ j • LinearMap.proj (g * P ^ j), ω, ω0, ?_, fun f hf => ?_⟩
  · simpa only [Finset.sum_range, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm (φ _)] using h
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    refine ⟨by rw [← key f (hf g), inv_mul_cancel_left₀ ω0], ?_⟩
    rw [← key (fun x => f (x * P⁻¹)) (by rw [← hf (g * P⁻¹)]; congr 1; group)]
    simp

theorem differentiableOn_laurent_functional {G : Type} (l : (G → ℂ) →ₗ[ℂ] ℂ) {L : ℂ → G → ℂ} (h : ∃ Y : ℤ →₀ G → ℂ, ∀ X, L X = Y.sum fun i y => X ^ i • y) :
    DifferentiableOn ℂ (fun X => l (L X)) {0}ᶜ := by
  obtain ⟨Y, h⟩ := h
  simp only [h, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  exact .fun_sum fun i _ => (differentiableOn_zpow i _ (.inl (by simp))).mul_const _

theorem wrap {G : Type} [Group G] (P : G) {n : ℕ} (hn : 1 ≤ n) {C : Set (G → ℂ)} {L T T' : (G → ℂ) → ℂ → G → ℂ} {β : Multiset ℂ} {q : ℝ}
    {c m z : ℂ} {e : ℤ} (hq : 0 < q) (hβ : ∀ b ∈ β, ‖b‖ ^ 2 < q) (hc : c ≠ 0) (hm : m ≠ 0) (hz : z ≠ 0)
    (per : ∀ w ∈ C, ∀ g, w (g * P ^ n) = w g ∧ ∀ X, T w X (g * P ^ n) = T w X g ∧ T' w X (g * P ^ n) = T' w X g)
    (lau : ∀ w ∈ C, ∃ Y : ℤ →₀ G → ℂ, ∀ X, L w X = Y.sum fun i y => X ^ i • y)
    (near : ∀ w ∈ C, ∀ᶠ X in 𝓝[≠] 0, L w X = pol β X • T w X)
    (far : ∀ w ∈ C, ∀ᶠ X in cocompact ℂ, ∀ g, L w X g = c * X ^ e * pol (β.map conj) (q * X)⁻¹ * T' w (q * X)⁻¹ (g * P⁻¹))
    (lim : ∀ w ∈ C, ∀ g, Tendsto (T w · g) (𝓝[≠] 0) (𝓝 (m * w g)) ∧ Tendsto (T' w · g) (𝓝[≠] 0) (𝓝 (m * w g)))
    {φ : G → ℂ} (hφ : φ ∈ C) (h0 : φ ≠ 0)
    (st : ∀ᶠ X in 𝓝[≠] 0, ∀ g, T φ X g - z * X * T φ X (g * P) = m * φ g ∧ T' φ X g - z * X * T' φ X (g * P⁻¹) = m * φ g) :
    ∀ w ∈ C, ∀ g, w (g * P) = c * w g := by
  obtain ⟨l, ω, ω0, l0, hl⟩ := functional P hn h0
  have ap {f f' : G → ℂ} {a : ℂ} (h : ∀ g, f g - a * f' g = m * φ g) : l f - a * l f' = m * l φ := by
    simpa using congrArg l (show f - a • f' = m • φ from funext h)
  obtain rfl : e = 0 := by
    refine expo (A := m * l φ) (B := c * ω * (m * l φ)) (z := z * ω⁻¹) (z' := z * ω) (differentiableOn_laurent_functional l (lau φ hφ)) hq hβ (by simp [*]) (by simp [*]) (by simp [*]) ?_ ?_
    · filter_upwards [near φ hφ, st] with X h h'
      rw [h, map_smul, ← ap fun g => (h' g).1, (hl _ fun g => ((per φ hφ g).2 X).1).1, smul_eq_mul]; ring
    · filter_upwards [far φ hφ, (inv_lim hq).eventually st] with X h h'
      rw [show L φ X = (_ : ℂ) • fun g => T' φ (q * X)⁻¹ (g * P⁻¹) from funext h, map_smul, ← ap fun g => (h' g).2,
        (hl _ fun g => ((per φ hφ g).2 _).2).2, smul_eq_mul]; ring
  intro w hw g
  have := const (differentiableOn_laurent_functional (.proj (g * P)) (lau w hw))
    (((pol_lim β).mul (lim w hw (g * P)).1).congr' <| by filter_upwards [near w hw] with X h; simp [h])
    (((((pol_lim (β.map conj)).mul (lim w hw g).2).comp (inv_lim hq)).const_mul c).congr' <| by
      filter_upwards [far w hw] with X h; simp [h, mul_assoc])
  exact mul_left_cancel₀ hm (by linear_combination this)

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
