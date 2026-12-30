import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.ind
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.DeepCharacters (dc IsPlacesOverModulus)
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ}

abbrev far : Filter ℂ := comap re atTop

theorem far_gt (σ : ℝ) : ∀ᶠ s in far, σ < s.re := tendsto_comap.eventually (eventually_gt_atTop σ)

theorem ext_far (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (h : ∀ᶠ s in far, f s = g s) : f = g := by
  obtain ⟨σ, h⟩ := eventually_atTop.1 (eventually_comap.1 h)
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := σ + 1) (fun z _ => df.analyticAt z) (fun z _ => dg.analyticAt z) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show σ < re (σ + 1) by simp)] with s hs using h _ (le_of_lt hs) s rfl

theorem mul_ne (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : f * g ≠ 0 := fun h =>
  (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := .univ) (fun z _ => df.analyticAt z) (fun z _ => dg.analyticAt z) (fun z _ => congrFun h z) isPreconnected_univ).elim
    (fun h => f0 (funext fun z => h z trivial)) fun h => g0 (funext fun z => h z trivial)

theorem ne_far (df : Differentiable ℂ f) (f0 : f ≠ 0) : ∃ᶠ s in far, f (1 - s) ≠ 0 := fun h => f0 (funext fun z => by
  simpa using congrFun (ext_far (f := fun s => f (1 - s)) (by fun_prop) (differentiable_const 0) (by simpa using h)) (1 - z))

theorem step {x y ω ω' : ℂ} (n : ‖ω‖ = 1) (n' : ‖ω'‖ = 1) (y0 : y ≠ 0) (h : ∀ᶠ j : ℕ in atTop, ∃ ρ > (0 : ℝ), x * ω ^ j = ρ * y * ω' ^ j) : ∃ ρ > (0 : ℝ), x = ρ * y := by
  obtain ⟨j, h⟩ := eventually_atTop.1 h
  obtain ⟨ρ, p, e⟩ := h j le_rfl
  obtain ⟨ρ', p', e'⟩ := h (j + 1) j.le_succ
  have a := congrArg norm e
  have a' := congrArg norm e'
  simp only [norm_mul, norm_pow, n, n', one_pow, mul_one, norm_real, Real.norm_of_nonneg p.le, Real.norm_of_nonneg p'.le] at a a'
  obtain rfl := mul_right_cancel₀ (norm_ne_zero_iff.2 y0) (a.symm.trans a')
  have o : ω' ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (n' ▸ one_ne_zero))
  obtain rfl : ω = ω' := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 p.ne') y0) o) (by linear_combination e' - ω * e)
  exact ⟨ρ, p, mul_right_cancel₀ o e⟩

theorem expo {a b : ℝ} {m m' : ℤ} (a0 : a ≠ 0) (h : ∃ᶠ y : ℝ in atTop, y ^ m * a = y ^ m' * b) : m = m' := by
  obtain ⟨y, e, p⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨z, e', p'⟩ := (h.and_eventually (eventually_gt_atTop y)).exists
  refine zpow_right_injective₀ (div_pos (p.trans p') p) ((one_lt_div p).2 p').ne' ?_
  simp only [div_zpow]
  rw [div_eq_div_iff (zpow_pos p _).ne' (zpow_pos p _).ne']
  exact mul_right_cancel₀ a0 (by linear_combination y ^ m' * e' - z ^ m' * e)

theorem key {S V : Finset (Pl K)} {a e l l' r A B A' B'} {ω ω' c : ℂ} {b} (h : Two S V a e l r A B (ω * c) b) (h' : Two S V a e l' r A' B' (ω' * c) b)
    (dA : Differentiable ℂ A) (dA' : Differentiable ℂ A') (A0 : A ≠ 0) {E : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hE : ∀ᶠ s in far, E s ≠ 0 ∧ ∏ u ∈ V, l u (e u * qs u s) = f s * E s ∧ ∏ u ∈ V, l' u (e u * qs u s) = g s * E s) :
    (∃ᶠ s in far, B' s * A (1 - s) ≠ 0) ∧ ∃ ρ > (0 : ℝ), ∀ᶠ s in far, f (1 - s) * ω * (B s * A' (1 - s)) = ρ * g (1 - s) * ω' * (B' s * A (1 - s)) := by
  obtain ⟨Z, ρ, σ, d, -, p, h⟩ := h
  obtain ⟨Z', ρ', σ', d', z', p', h'⟩ := h'
  have ev : ∀ᶠ s in far, (f * Z * A') s = (g * Z' * A) s ∧ ∃ L ≠ 0, Z (1 - s) = ρ * ω * B s * c * L ∧ Z' (1 - s) = ρ' * ω' * B' s * c * L := by
    filter_upwards [far_gt σ, far_gt σ', hE] with s hs hs' ⟨E0, e1, e2⟩
    obtain ⟨L, L', -, n, x, y, h1, h2⟩ := h s hs
    obtain ⟨_, _, -, -, x', y', h1', h2'⟩ := h' s hs'
    obtain rfl := x.unique x'
    obtain rfl := y.unique y'
    rw [e1] at h1
    rw [e2] at h1'
    exact ⟨mul_right_cancel₀ E0 (by simp only [Pi.mul_apply]; linear_combination A' s * h1 - A s * h1'), _, mul_ne_zero (exp_ne_zero (b * s)) n, by rw [h2]; ring, by rw [h2']; ring⟩
  have i := ext_far (by fun_prop) (by fun_prop) (ev.mono fun _ h => h.1)
  have fr : ∃ᶠ s in far, B' s * A (1 - s) ≠ 0 ∧ c ≠ 0 := ((ne_far (d'.mul dA) (mul_ne d' dA z' A0)).and_eventually ev).mono fun s ⟨n, _, L, _, _, e⟩ => by
    simp only [Pi.mul_apply, e, mul_ne_zero_iff] at n ⊢; tauto
  refine ⟨fr.mono fun _ h => h.1, ρ' / ρ, div_pos p' p, ev.mono fun s ⟨_, L, n, e, e'⟩ => ?_⟩
  have i := congrFun i (1 - s)
  have := ofReal_ne_zero.2 p.ne'
  simp only [Pi.mul_apply, e, e'] at i
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero this fr.exists.choose_spec.2) n) ?_
  push_cast
  linear_combination (exp := 1) i - ρ' * g (1 - s) * ω' * (B' s * A (1 - s)) * c * L * mul_inv_cancel₀ this

theorem mem_under (M : ℕ) (v : Pl K) : (M : 𝓞 ℚ) ∈ (v.under (𝓞 ℚ)).asIdeal ↔ (M : 𝓞 K) ∈ v.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 K))]; rfl

theorem conj_dirichletValue_ne_zero {M j : ℕ} {T} (h : IsPlacesOverModulus M T) (χ : DirichletCharacter ℂ (M ^ j)) {u : Pl K} (hu : u ∉ T) : conj (dc χ u) ≠ 0 := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, hp⟩ := e.surjective (u.under (𝓞 ℚ))
  rw [h.2, ← mem_under, ← hp, ((he p).2 M).1, ← p.2.coprime_iff_not_dvd] at hu
  rw [map_ne_zero, Proofs₂.QuadraticPoleOrdersProof.dc_eq_resC_dc (k := ℚ) numberFieldPlaces_aux_holds χ, characterBaseChange, ← hp, dc, (he p).1]
  exact pow_ne_zero _ (((ZMod.isUnit_iff_coprime _ _).2 (hu.pow_right j)).map χ).ne_zero

theorem residueCpow_place_ne_zero (u : Pl K) (s : ℂ) : qs u s ≠ 0 := G.pow_ne (two_pos.trans_le ((numberFieldPlaces_residueCard_holds K).1 u)) _

abbrev DirichletCharacterFamily := ∀ M j : ℕ, DirichletCharacter ℂ (M ^ (2 * j)) → ℂ
def Fam (M₁ : ℕ) (S : Finset (Pl K)) (a β : Sys K) (C : Pl K → ℂ) (m : Pl K → ℤ) (g : DirichletCharacterFamily) (n : ℕ) : Prop :=
  ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ A ≠ 0 ∧ ∀ M T, M ∣ M₁ → IsPlacesOverModulus M T → ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ᶠ j in atTop, ∀ χ, IsDeepEvenCharacterNegOne M j χ →
    Two S (S \ T) a (fun u => conj (dc χ u)) (fun u X => C u * X ^ m u * eulerFactorPolynomial (β u) X) (fun u => eul' u (β u)) A B (ω ^ j * g M j χ) (2 * j * n * Real.log M)

theorem cmp (li : St_lift) {M₁ M₀ S T} {a β : Sys K} {C C' m m' g n w} (h : Fam M₁ S a β C m g n) (h' : Fam M₁ S a β C' m' g n) (e1 : IsPlacesOverModulus M₁ S) (e0 : IsPlacesOverModulus M₀ T) (dv : M₀ ∣ M₁)
    (hw : S \ T = {w}) (c : ‖C w‖ = 1) (c' : ‖C' w‖ = 1) : m w = m' w ∧ C w = C' w := by
  obtain ⟨A, B, dA, A0, h⟩ := h
  obtain ⟨A', B', dA', -, h'⟩ := h'
  obtain ⟨ω, n, k⟩ := h M₁ S dvd_rfl e1
  obtain ⟨ω', n', k'⟩ := h' M₁ S dvd_rfl e1
  have one : ∀ᶠ j : ℕ in atTop, (∃ᶠ s in far, B' s * A (1 - s) ≠ 0) ∧ ∃ ρ > (0 : ℝ), ∀ᶠ s in far, 1 * ω ^ j * (B s * A' (1 - s)) = ρ * 1 * ω' ^ j * (B' s * A (1 - s)) := by
    filter_upwards [k, k', eventually_ge_atTop 2] with j k k' hj
    obtain ⟨χ, x⟩ := li.1 M₁ j e1.1 hj
    exact key (E := 1) (f := fun _ => 1) (g := fun _ => 1) (k χ x) (k' χ x) dA dA' A0 (differentiable_const 1) (differentiable_const 1) (by simp)
  obtain ⟨j, fr, ρ, -, e⟩ := one.exists
  obtain ⟨t, e⟩ : ∃ t, ∀ᶠ s in far, B s * A' (1 - s) = t * (B' s * A (1 - s)) := ⟨ρ * ω' ^ j / ω ^ j, e.mono fun s e => by
    have : ω ≠ 0 := norm_ne_zero_iff.1 (n ▸ one_ne_zero)
    field_simp; linear_combination e⟩
  obtain ⟨t, p, rfl⟩ := step (x := t) n n' one_ne_zero (one.mono fun j ⟨_, ρ, p, x⟩ => ⟨ρ, p,
    have ⟨s, z, x, e⟩ := (fr.and_eventually (x.and e)).exists
    mul_right_cancel₀ z (by linear_combination x - ω ^ j * e)⟩)
  obtain ⟨ω, n, k⟩ := h M₀ T dv e0
  obtain ⟨ω', n', k'⟩ := h' M₀ T dv e0
  have q1 := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 w)
  have nq (s : ℂ) : ‖qs w s‖ = q w ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos (one_pos.trans q1) _
  have dq : Differentiable ℂ (qs w) := differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.2 (one_pos.trans q1).ne'))
  have two : ∀ᶠ j : ℕ in atTop, m w = m' w ∧ ∃ ρ > (0 : ℝ), C w * t * ω ^ j = ρ * C' w * ω' ^ j := by
    filter_upwards [k, k', eventually_ge_atTop 2] with j k k' hj
    obtain ⟨χ, x⟩ := li.1 M₀ j e0.1 hj
    have x0 := conj_dirichletValue_ne_zero e0 χ (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)).2
    set y := conj (dc χ w)
    have y0 (s) := mul_ne_zero x0 (residueCpow_place_ne_zero w s)
    have d (c : ℂ) (m : ℤ) : Differentiable ℂ fun s => c * (y * qs w s) ^ m := ((dq.const_mul y).zpow (.inl y0)).const_mul c
    have t0 : Tendsto (fun s => y * qs w s) far (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2 (by
        simpa only [nq, Function.comp_def] using (tendsto_rpow_atBot_of_base_gt_one _ q1).comp (tendsto_neg_atTop_atBot.comp tendsto_comap))).const_mul y
    have ce : Continuous (eulerFactorPolynomial (β w)) := (G.dprod (β w) (fun z X => 1 - z * X) fun _ => by fun_prop).continuous
    obtain ⟨-, ρ, p', i⟩ := key (E := fun s => eulerFactorPolynomial (β w) (y * qs w s)) (k χ x) (k' χ x) dA dA' A0 (d (C w) (m w)) (d (C' w) (m' w))
      ((((ce.tendsto 0).comp t0).eventually_ne (b₂ := 0) (by simp [eulerFactorPolynomial])).mono fun s n => ⟨n, by simp [hw, y]⟩)
    have i : ∃ᶠ s in far, C w * (y * qs w (1 - s)) ^ m w * ω ^ j * t = ρ * (C' w * (y * qs w (1 - s)) ^ m' w) * ω' ^ j :=
      (fr.and_eventually (i.and e)).mono fun s ⟨z, i, e⟩ => mul_right_cancel₀ z (by rw [← i, e]; ring)
    have tt : Tendsto (fun s => ‖y * qs w (1 - s)‖) far atTop := by
      simpa [nq, ← sub_eq_add_neg] using ((tendsto_rpow_atTop_of_base_gt_one _ q1).comp (tendsto_atTop_add_const_right far (-1) tendsto_comap)).const_mul_atTop (norm_pos_iff.2 x0)
    have em : m w = m' w := expo (b := ρ) p.ne' (tt.frequently (i.mono fun s i => by
      simpa [-norm_mul, norm_mul (C w), norm_mul (C' w), norm_mul _ (t : ℂ), norm_mul _ (ω ^ j), norm_mul _ (ω' ^ j), norm_mul (ρ : ℂ), c, c', n, n', abs_of_pos p, abs_of_pos p', mul_comm ρ] using congrArg norm i))
    obtain ⟨s, i⟩ := i.exists
    exact ⟨em, ρ, p', mul_right_cancel₀ (zpow_ne_zero (m' w) (y0 (1 - s))) (by rw [em] at i; linear_combination i)⟩
  obtain ⟨ρ, p', e⟩ := step n n' (norm_ne_zero_iff.1 (c' ▸ one_ne_zero)) (two.mono fun _ h => h.2)
  obtain rfl : t = ρ := by simpa [c, c', abs_of_pos p, abs_of_pos p'] using congrArg norm e
  exact ⟨two.exists.choose_spec.1, mul_right_cancel₀ (ofReal_ne_zero.2 p.ne') (e.trans (mul_comm ..))⟩

end GeneralLinearForms.EpsilonFactors₂.ind
