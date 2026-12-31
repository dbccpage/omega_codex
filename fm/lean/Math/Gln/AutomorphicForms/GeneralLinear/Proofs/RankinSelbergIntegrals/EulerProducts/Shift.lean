import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergShiftIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.RankinSelbergIntegrals

theorem ne_of_re {s : ℂ} (hs : 2 < s.re) (x : ℝ) : s - 1 - x * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem ident (P Q : ℂ → ℂ) (hP : DifferentiableOn ℂ P {s | 0 < s.re}) (hQ : DifferentiableOn ℂ Q {s | 0 < s.re})
    (h : ∀ s : ℂ, 2 < s.re → P s = Q s) : P 1 = Q 1 := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h3 : P =ᶠ[𝓝 (3 : ℂ)] Q := by
    filter_upwards [(isOpen_lt continuous_const continuous_re : IsOpen {s : ℂ | 2 < s.re}).mem_nhds (by simp; norm_num : (3 : ℂ) ∈ {s : ℂ | 2 < s.re})] with s hs
    exact h s hs
  exact (hP.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hQ.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (3 : ℂ) ∈ {s : ℂ | 0 < s.re}) h3 (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})

theorem pure (H1 H2 H3 H4 : ℂ → ℂ) (u u2 u3 u4 : ℝ) (m2 m3 m4 : ℕ) (d1 : DifferentiableOn ℂ H1 {s | 0 < s.re})
    (d2 : DifferentiableOn ℂ H2 {s | 0 < s.re}) (d3 : DifferentiableOn ℂ H3 {s | 0 < s.re})
    (d4 : DifferentiableOn ℂ H4 {s | 0 < s.re}) (h1 : H1 1 ≠ 0) (h2 : H2 (1 + u * I) ≠ 0)
    (he : ∀ s : ℂ, 2 < s.re → H1 s / (s - 1 - (0 : ℝ) * I) ^ 1 * (H2 (s + u * I) / (s + u * I - 1 - u2 * I) ^ m2) =
      H3 (s + u * I) / (s + u * I - 1 - u3 * I) ^ m3 * (H4 s / (s - 1 - u4 * I) ^ m4)) :
    (m3 ≠ 0 ∧ u3 = u) ∨ (m4 ≠ 0 ∧ u4 = 0) := by
  have sh : ∀ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} → DifferentiableOn ℂ (fun s => H (s + u * I)) {s | 0 < s.re} :=
    fun H d => d.comp (by fun_prop) fun s hs => by simpa using hs
  have key := ident (fun s => H1 s * H2 (s + u * I) * (s + u * I - 1 - u3 * I) ^ m3 * (s - 1 - u4 * I) ^ m4)
    (fun s => H3 (s + u * I) * H4 s * (s - 1 - (0 : ℝ) * I) ^ 1 * (s + u * I - 1 - u2 * I) ^ m2)
    (((d1.mul (sh _ d2)).mul (by fun_prop)).mul (by fun_prop)) ((((sh _ d3).mul d4).mul (by fun_prop)).mul (by fun_prop))
    fun s hs => by
      have hs' : 2 < (s + u * I).re := by simpa using hs
      have a1 := ne_of_re hs 0
      have a2 := pow_ne_zero m2 (ne_of_re hs' u2)
      have a3 := pow_ne_zero m3 (ne_of_re hs' u3)
      have a4 := pow_ne_zero m4 (ne_of_re hs u4)
      have := he s hs
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero 1 a1) a2) (mul_ne_zero a3 a4)] at this
      linear_combination this
  simp only [sub_self, ofReal_zero, zero_mul, pow_one, mul_zero, zero_mul, mul_eq_zero, h1, h2, false_or, pow_eq_zero_iff',
    or_false] at key
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · left
    refine ⟨b, ?_⟩
    have := congrArg Complex.im a
    simp at this
    linarith
  · right
    refine ⟨b, ?_⟩
    have := congrArg Complex.im a
    simpa using this

theorem multisetTensor_map_mul_left₂ (a b : Multiset ℂ) (c : ℂ) : ten (a.map (· * c)) b = (ten a b).map (· * c) := by
  simp only [ten, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_right_comm]

theorem eul_map (a : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (a.map (· * c)) X = eulerFactorPolynomial a (c * X) := by
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp_def, mul_assoc]

theorem pow_one_of (a : Multiset ℂ) (x : ℂ) (h0 : a.prod ≠ 0) (h : a = a.map (· * x)) : x ^ a.card = 1 := by
  have := congrArg Multiset.prod h
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate] at this
  exact (mul_eq_left₀ h0).1 this.symm

variable {k : Type} [Field k] [NumberField k]

theorem q_pos (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem normPower_mul_normPower (v : Pl k) (s t : ℂ) : qs v t * qs v s = qs v (s + t) := by
  rw [qs, qs, qs, ← cpow_add _ _ (by exact_mod_cast (q_pos v).ne')]; ring_nf

theorem normPower_imaginary_pow (v : Pl k) (u : ℝ) (n : ℕ) : qs v (u * I) ^ n = qs v (((n * u : ℝ) : ℂ) * I) := by
  rw [qs, qs, ← cpow_nat_mul]; push_cast; ring_nf

theorem shift (S : Finset (Pl k)) (γ : Sys k) (L : ℂ → ℂ) (u : ℝ) (h : IsEuler S (fun v => eulerFactorPolynomial (γ v)) L) :
    IsEuler S (fun v => eulerFactorPolynomial ((γ v).map (· * qs v (u * I)))) fun s => L (s + u * I) := by
  intro s hs
  have := h (s + u * I) (by simpa using hs)
  simpa only [eul_map, normPower_mul_normPower] using this

end GeneralLinearForms.Proofs₂.RankinSelbergShiftIdentities
