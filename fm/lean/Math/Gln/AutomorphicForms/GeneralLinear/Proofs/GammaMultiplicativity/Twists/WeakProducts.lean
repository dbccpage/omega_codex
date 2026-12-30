import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakProductTwists
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.LocalZetaFunction

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : LocalZetaFunction.SatakeParametersUnique → WeakProductTwist := by
  intro hsatU k _ _ c d c' W θ F' hW hc hF
  have hall := Filter.eventually_all.2 hF
  filter_upwards [hW, hc, hall] with u h1 h2 h3
  obtain ⟨a, b, ha, hb, β, hβ, hten⟩ := h1
  obtain ⟨a₁, e, ha₁, he, hc'⟩ := h2
  have e1 : a₁ = a := hsatU k u c.n c.φ a₁ a c.cusp.ne ha₁ ha
  subst e1
  obtain ⟨ϖ, hϖ⟩ := exUnif u
  have hF' : ∀ i, RamanujanSelberg.Sat u (F' i).φ ((β i).map (· * e)) := fun i => by
    obtain ⟨a', e', h4, h5, h6⟩ := h3 i
    have e2 : a' = β i := hsatU k u _ _ a' (β i) (W.f i).cusp.ne h4 (hβ i)
    have e3 : e' = e := by
      have x1 := h5 ϖ 1 hϖ
      have x2 := he ϖ 1 hϖ
      rw [zpow_one] at x1 x2
      rw [← x1, x2]
    rw [e2, e3] at h6
    exact h6
  refine ⟨a₁.map (· * e), b, hc', hb, fun i => (β i).map (· * e), hF', ?_⟩
  have t1 : ten (a₁.map (· * e)) b = (ten a₁ b).map (· * e) := by
    unfold ten
    rw [Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun x _ => ?_
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun y _ => by simp only [Function.comp]; ring
  have ms : ∀ (g : ℂ → ℂ) (s : Fin W.r → Multiset ℂ), (∑ i, s i).map g = ∑ i, (s i).map g := fun g s => map_sum (Multiset.mapAddMonoidHom g) s Finset.univ
  rw [t1, hten, ms]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ => by simp only [Function.comp]; ring

end GeneralLinearForms.Proofs₂.WeakProductTwists
