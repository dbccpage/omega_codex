import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.TwistPole

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

theorem ms (hps : GeneralLinearForms.EulerProductPoles.PowerSumTensorRules) (x : Multiset ℂ) (c : ℂ) (f : ℕ) :
    ten (x.map (· ^ f)) ((((x.map (· ^ f)).map (· * c ^ f)).map conj).map conj) = ((ten x x).map (· * c)).map (· ^ f) := by
  have h1 : (((x.map (· ^ f)).map (· * c ^ f)).map conj).map conj = (x.map (· ^ f)).map (· * c ^ f) := by
    rw [Multiset.map_map]; simp
  rw [h1, tensor_map_mul_right₃, hps.tensor_map_pow, Multiset.map_map, Multiset.map_map]
  congr 1; funext z; simp [mul_pow]

theorem c1 (hps : GeneralLinearForms.EulerProductPoles.St_ps) (heul : GeneralLinearForms.EulerProductPoles.AllFieldsEulerProductRules) (hpush : GeneralLinearForms.EulerProductPoles.St_eulPush) (hok : satakeSystemTheory.Ok)
    {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']
    (κ l : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k')) (a : Sys k) (hQ : QuadLaw k' κ S) (hO : Over S S')
    (hra : satakeSystemTheory.Cusp S' (res k' a)) (hrl : satakeSystemTheory.Cusp S' (ch (characterBaseChange k' l)))
    (u : ℝ) (Hp Hm : ℂ → ℂ) (hHp : DifferentiableOn ℂ Hp {s | 0 < s.re}) (hHm : DifferentiableOn ℂ Hm {s | 0 < s.re})
    (hEp : IsEuler S (fun v => eulerFactorPolynomial (asP (a v) (l v) (l v * κ v))) fun s => Hp s / (s - 1 - u * I))
    (hEm : IsEuler S (fun v => eulerFactorPolynomial (asP (a v) (l v * κ v) (l v))) fun s => Hm s / (s - 1 - u * I)) :
    ∃ (H₃ : ℂ → ℂ) (u' : ℝ) (m' : ℕ), DifferentiableOn ℂ H₃ {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → H₃ s ≠ 0) ∧
      IsEuler S' (fun w => eulerFactorPolynomial (ten (res k' a w) (SatakeSystemBackground.cj (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) w)))
        (fun s => H₃ s / (s - 1 - u' * I) ^ m') ∧
      ((m' = 1 ∧ EqOff S' (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) (SatakeSystemBackground.tw (res k' a) fun v => qs v (u' * I))) ∨
        (m' = 0 ∧ ¬ EqOff S' (res k' a) (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))))) ∧
      ∀ s : ℂ, 0 < s.re → Hp s * Hm s * (s - 1 - u' * I) ^ m' = H₃ s * (s - 1 - u * I) ^ 2 := by
  have hB' : satakeSystemTheory.Cusp S' (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) :=
    (hok.api k').cj _ _ ((hok.api k').tw _ _ _ hra hrl)
  obtain ⟨H₃, u', m', hH₃, hH₃0, hE₃, hor⟩ := hok.g3 k' S' _ _ hra hB'
  refine ⟨H₃, u', m', hH₃, hH₃0, hE₃, hor, ?_⟩
  have hps' : GeneralLinearForms.EulerProductPoles.PowerSumTensorRules := hps
  let γ₀ : Sys k := fun v => (ten (a v) (a v)).map (· * l v)
  have e1 : ∀ w ∉ S', (fun X => eulerFactorPolynomial (ten (res k' a w) (SatakeSystemBackground.cj (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) w)) X) =
      fun X => eulerFactorPolynomial (res k' γ₀ w) X := fun w _ =>
    congrArg (fun m => fun X => eulerFactorPolynomial m X) (ms hps' (a (w.under (𝓞 k))) (l (w.under (𝓞 k))) (w.asIdeal.inertiaDeg (𝓞 k)))
  have hE₃' := (heul k').congr S' _ (fun w => eulerFactorPolynomial (res k' γ₀ w)) _ _ e1 (fun s _ => rfl) hE₃
  have hpE := hpush k k' κ S S' γ₀ _ hQ hO hE₃'
  have hmul := (heul k).mul S (fun v => asP (a v) (l v) (l v * κ v)) (fun v => asP (a v) (l v * κ v) (l v)) _ _ hEp hEm
  have e2 : ∀ v ∉ S, (fun X => eulerFactorPolynomial (asP (a v) (l v) (l v * κ v) + asP (a v) (l v * κ v) (l v)) X) =
      fun X => eulerFactorPolynomial (dbl γ₀ κ v) X := by
    intro v _
    funext X
    congr 1
    rw [hps'.asP_add]
    show _ = γ₀ v + (γ₀ v).map (· * κ v)
    simp only [γ₀, Multiset.map_map, Function.comp_def, mul_assoc]
  have hmul' := (heul k).congr S _ (fun v => eulerFactorPolynomial (dbl γ₀ κ v)) _ _ e2 (fun s _ => rfl) hmul
  have heq2 : ∀ s : ℂ, 2 < s.re → Hp s * Hm s * (s - 1 - u' * I) ^ m' = H₃ s * (s - 1 - u * I) ^ 2 := by
    intro s hs
    have h := (hmul' s hs).unique (hpE s hs)
    have h1 : s - 1 - u * I ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have h2 : (s - 1 - u' * I) ^ m' ≠ 0 := pow_ne_zero _ fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    beta_reduce at h
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h1) h2] at h
    linear_combination h
  have hU : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have hf1 : AnalyticOnNhd ℂ (fun s => Hp s * Hm s * (s - 1 - u' * I) ^ m') {s | 0 < s.re} :=
    fun s hs => ((analyticAt_of_differentiableOn_re_pos₂ hHp s hs).mul (analyticAt_of_differentiableOn_re_pos₂ hHm s hs)).mul (by fun_prop)
  have hf2 : AnalyticOnNhd ℂ (fun s => H₃ s * (s - 1 - u * I) ^ 2) {s | 0 < s.re} :=
    fun s hs => (analyticAt_of_differentiableOn_re_pos₂ hH₃ s hs).mul (by fun_prop)
  have hev : (fun s => Hp s * Hm s * (s - 1 - u' * I) ^ m') =ᶠ[𝓝 (3 : ℂ)] fun s => H₃ s * (s - 1 - u * I) ^ 2 := by
    have ho : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by norm_num
    filter_upwards [ho.mem_nhds hm] with s hs using heq2 s hs
  have hon := hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hU (by norm_num) hev
  exact fun s hs => hon hs
end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
