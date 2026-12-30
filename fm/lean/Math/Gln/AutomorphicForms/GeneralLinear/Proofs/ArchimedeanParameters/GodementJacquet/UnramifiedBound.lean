import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Proofs₂.UnramifiedBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanParameters

theorem ext1 (hlog : RankinSelbergIntegrals.St_log) {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k) (H : ℂ → ℂ) (σ : ℝ) (n : ℕ)
    (hγ : ∀ v ∉ S, (γ v).card ≤ n ∧ ∀ z ∈ γ v, ‖z‖ ≤ q v ^ (1 / 2 : ℝ)) (hH : Differentiable ℂ H)
    (hp : ∀ s : ℂ, σ < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (H s)) : IsEuler S (fun v => eulerFactorPolynomial (γ v)) H := by
  obtain ⟨h1, h2⟩ := hlog k S γ
  have hs := h1 n (1 / 2) (7 / 4) hγ (by norm_num)
  obtain ⟨_, hd, hP⟩ := h2 (7 / 4) hs
  set U : Set ℂ := {s | (7 / 4 : ℝ) < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (7 / 4)).isPreconnected
  have aH : AnalyticOnNhd ℂ H U := fun z _ => hH.analyticAt z
  have aL : AnalyticOnNhd ℂ (fun s => exp (∑' p, RankinSelbergIntegrals.ls S γ s p)) U := (hd.cexp).analyticOnNhd hUo
  set z₀ : ℂ := ((max σ (7 / 4) + 1 : ℝ) : ℂ) with hz₀
  have hz₀U : z₀ ∈ U := by
    show (7 / 4 : ℝ) < z₀.re
    rw [hz₀, Complex.ofReal_re]; linarith [le_max_right σ (7 / 4)]
  have hev : H =ᶠ[𝓝 z₀] fun s => exp (∑' p, RankinSelbergIntegrals.ls S γ s p) := by
    have ho : IsOpen {s : ℂ | max σ (7 / 4) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : z₀ ∈ {s : ℂ | max σ (7 / 4) < s.re} := by
      show max σ (7 / 4) < z₀.re
      rw [hz₀, Complex.ofReal_re]; linarith
    filter_upwards [ho.mem_nhds hm] with s hs'
    have hs'' : max σ (7 / 4) < s.re := hs'
    exact (hp s (lt_of_le_of_lt (le_max_left _ _) hs'')).unique (hP s (lt_of_le_of_lt (le_max_right _ _) hs''))
  have heq := aH.eqOn_of_preconnected_of_eventuallyEq aL hUc hz₀U hev
  intro s hs2
  have hsU : s ∈ U := by show (7 / 4 : ℝ) < s.re; linarith
  rw [heq hsU]
  exact hP s hsU

theorem le_rpow_half_of_sq_lt {x Q : ℝ} (hx : 0 ≤ x) (h : x ^ 2 < Q) : x ≤ Q ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le h.le

theorem main : RankinSelbergIntegrals.SatakeTheoryBasicProperties → RankinSelbergIntegrals.St_log → TwistedEulerProductEntireProperties := by
  intro hapi hlog k _ _ _ _ f T a e H H' σ hp he hH hH' hLR
  have hc : satakeSystemTheory.Cusp T a := ⟨f, hp⟩
  have huni := (hapi k).uni T a hc
  constructor
  · refine ext1 hlog T (fun v => (a v).map (· * e v)) H σ f.n (fun v hv => ⟨by rw [Multiset.card_map, (hp v hv).1], fun z hz => ?_⟩) hH fun s hs => ?_
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul]
      calc ‖w‖ * ‖e v‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (he v).1 (norm_nonneg _)
        _ = ‖w‖ := mul_one _
        _ ≤ _ := le_rpow_half_of_sq_lt (norm_nonneg _) ((huni v hv).2 w hw)
    · have := (hLR s hs).1
      unfold LR at this
      refine this.congr_fun ?_ |> fun h => h
      intro v
      unfold eulerFactorPolynomial
      rw [Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring
  · refine ext1 hlog T (fun v => (a v).map fun z => (z * e v)⁻¹) H' σ f.n (fun v hv => ⟨by rw [Multiset.card_map, (hp v hv).1], fun z hz => ?_⟩) hH' fun s hs => ?_
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      have hw' : w⁻¹ ∈ (a v).map conj := by rw [← (huni v hv).1]; exact Multiset.mem_map_of_mem _ hw
      obtain ⟨w', hw'', e'⟩ := Multiset.mem_map.1 hw'
      rw [mul_inv, norm_mul, ← e', RCLike.norm_conj]
      calc ‖w'‖ * ‖(e v)⁻¹‖ ≤ ‖w'‖ * 1 := mul_le_mul_of_nonneg_left (he v).2 (norm_nonneg _)
        _ = ‖w'‖ := mul_one _
        _ ≤ _ := le_rpow_half_of_sq_lt (norm_nonneg _) ((huni v hv).2 w' hw'')
    · have := (hLR s hs).2
      unfold LR iv at this
      refine this.congr_fun ?_ |> fun h => h
      intro v
      unfold eulerFactorPolynomial
      rw [Multiset.map_map, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; rw [mul_inv]; ring

end GeneralLinearForms.Proofs₂.UnramifiedBound
