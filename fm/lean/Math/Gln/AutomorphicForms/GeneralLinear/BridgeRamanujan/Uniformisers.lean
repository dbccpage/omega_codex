import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.FinitePlaceLocalData
open GeneralLinearForms.RankinSelbergDefinitions

variable {E : Type} [Field E] [NumberField E] (B : AdelicAnalysis.AdeleComponentProperties E) (v : Pl E)
include B

theorem pv_adeleAt (y) : pv v (adeleAt v y) = y := (B.ev v y).2.1

theorem cut (x : Ad E) : adeleAt v 1 * x = adeleAt v (pv v x) := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_mul]; exact ((congrArg (· * _) (B.ev v 1).1).trans (zero_mul _)).trans (B.ev v _).1.symm
  · rw [map_mul]
    by_cases h : w = v
    · subst h; rw [pv_adeleAt B, pv_adeleAt B, one_mul]
    · exact ((congrArg (· * _) ((B.ev v 1).2.2 w h)).trans (zero_mul _)).trans ((B.ev v _).2.2 w h).symm

theorem small (y) : Small (adeleAt v y) ↔ Valued.v y < 1 := by
  have n : Valued.v y < 1 ↔ ‖y‖ < 1 := by
    have := ((B.nrm v 1).2.2 y).1
    rw [norm_one, map_one] at this
    rw [← not_le, ← this, not_le]
  rw [small_iff, n, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  constructor
  · intro h
    have := ((B.cont.2.2 v).1.tendsto 0).comp h
    rw [map_zero] at this
    exact this.congr fun m => by rw [Function.comp_apply, map_pow, pv_adeleAt B]
  · intro h
    have c : Continuous (adeleAt v) := (B.cont.2.2 v).2
    have := (c.tendsto 0).comp ((tendsto_add_atTop_iff_nat 1).2 h)
    rw [map_zero] at this
    refine (tendsto_add_atTop_iff_nat 1).1 (this.congr fun m => ?_)
    rw [Function.comp_apply]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, map_mul, ih, ← pow_succ]

theorem pr (x : Ad E) : InFactorPrimeIdeal (adeleAt v 1) x ↔ ∃ y, Valued.v y < 1 ∧ x = adeleAt v y := by
  constructor
  · rintro ⟨h, s⟩
    have e : x = adeleAt v (pv v x) := h.symm.trans (cut B v x)
    exact ⟨_, (small B v _).1 (e ▸ s), e⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨(map_mul (adeleAt v) 1 y).symm.trans (by rw [one_mul]), (small B v y).2 h⟩

theorem inFactorPrimeIdeal_adeleAt_iff (y) : InFactorPrimeIdeal (adeleAt v 1) (adeleAt v y) ↔ Valued.v y < 1 :=
  ⟨fun h => (small B v y).1 h.2, fun h => (pr B v _).2 ⟨y, h, rfl⟩⟩

theorem int (x : Ad E) : In (adeleAt v 1) x ↔ ∃ y ∈ v.adicCompletionIntegers E, x = adeleAt v y := by
  constructor
  · rintro ⟨h, s⟩
    have e : x = adeleAt v (pv v x) := h.symm.trans (cut B v x)
    refine ⟨_, ?_, e⟩
    generalize pv v x = y at e
    subst e
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    by_contra k
    rw [not_le] at k
    have y0 : y ≠ 0 := by rintro rfl; simp at k
    have := s _ ((inFactorPrimeIdeal_adeleAt_iff B v y⁻¹).2 (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ k))
    have e : adeleAt v y * adeleAt v y⁻¹ = adeleAt v 1 := by rw [← map_mul, mul_inv_cancel₀ y0]
    have := (inFactorPrimeIdeal_adeleAt_iff B v 1).1 (e ▸ this)
    simp at this
  · rintro ⟨y, h, rfl⟩
    refine ⟨(map_mul (adeleAt v) 1 y).symm.trans (by rw [one_mul]), fun z hz => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (pr B v z).1 hz
    refine (pr B v _).2 ⟨y * t, ?_, (map_mul _ _ _).symm⟩
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
    rw [map_mul]
    exact (mul_le_of_le_one_left' h).trans_lt ht

omit B in
theorem lt_one (z : WithZero (Multiplicative ℤ)) : z < 1 ↔ z ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · rw [← WithZero.exp_log h, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]; omega

theorem unif (x : Ad E) : Unif (adeleAt v 1) x ↔ ∃ ϖ : (v.adicCompletion E)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) ∧ x = adeleAt v ϖ.1 := by
  constructor
  · rintro ⟨h, s⟩
    obtain ⟨y, hy, rfl⟩ := (pr B v x).1 h
    obtain ⟨p, hp⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective E v (WithZero.exp (-1 : ℤ))
    obtain ⟨z, hz, e⟩ := s _ ((inFactorPrimeIdeal_adeleAt_iff B v p).2 ((lt_one _).2 hp.le))
    obtain ⟨t, ht, rfl⟩ := (int B v z).1 hz
    have e' : p = y * t := by
      have := congrArg (pv v) (e.trans (map_mul (adeleAt v) y t).symm)
      rwa [pv_adeleAt B, pv_adeleAt B] at this
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at ht
    have k : Valued.v y = WithZero.exp (-1 : ℤ) := le_antisymm ((lt_one _).1 hy) (by rw [← hp, e', map_mul]; exact mul_le_of_le_one_right' ht)
    have y0 : y ≠ 0 := by rintro rfl; rw [map_zero] at k; exact WithZero.exp_ne_zero k.symm
    exact ⟨Units.mk0 y y0, k, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(inFactorPrimeIdeal_adeleAt_iff B v _).2 ((lt_one _).2 hp.le), fun z hz => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (pr B v z).1 hz
    refine ⟨adeleAt v (p.1⁻¹ * t), (int B v _).2 ⟨_, ?_, rfl⟩, Eq.trans ?_ (map_mul (adeleAt v) _ _)⟩
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hp]
      exact inv_mul_le_one_of_le₀ ((lt_one _).1 ht) zero_le'
    · rw [mul_inv_cancel_left₀ p.ne_zero]

omit B in
theorem main : AdelicAnalysis.St_bas → RamanujanBridge.St_loc := fun b E _ _ v x => ⟨pr (b E) v x, int (b E) v x, unif (b E) v x⟩
