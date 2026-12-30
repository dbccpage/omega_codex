import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_fin
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : NumberFieldPlaces.St_q1 → LocalZetaFunction.SatakeParametersUnique → ExactTransfers.St_max → ExactTransfers.St_CS → ExactTransfers.IsobaricParameterRules → ExactTransfers.St_fin := by
  intro hq sU mx CS hl k _ _ Y γ hU hY
  choose g g1 g2 g3 using fun i => mx k (Y.f i) (hY.mono fun v ⟨b, hb, _⟩ => ⟨b i, hb i⟩)
  choose l hl' using fun i => (g3 i).2.1
  have k1 : ∀ i v a, Sat v (Y.f i).φ a → Sat v (g i).φ a := fun i => ((g3 i).2.2 _ ((g2 i).mono fun _ ⟨r, r1, r2⟩ => ⟨r, r2, r1⟩)).1
  refine ⟨⟨Y.r, g, Y.x⟩, Finset.sum_congr rfl fun i _ => g1 i, hU, fun v a ⟨α, h1, h2⟩ hh => ⟨fun i => α i, fun i => ?_, ?_⟩, fun L hL τ => ?_⟩
  · have q1 : 1 < q v := by have := (hq k).1 v; linarith
    have lq := Real.log_pos q1
    have mem : ∀ x ∈ α i, x ∈ a := fun x hx => h2 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hx⟩
    obtain ⟨g', s1, s2⟩ := CS k v (Y.f i) (α i) (h1 i) fun x hx y hy e => by
      have a1 := (abs_lt.1 (hh x (mem x hx))).2
      have a2 := (abs_lt.1 (hh y (mem y hy))).1
      have y0 : y ≠ 0 := fun z => (h1 i).2.1 (z ▸ hy)
      rw [ht, div_lt_iff₀ lq, e, norm_mul, norm_real, Real.norm_of_nonneg (by linarith), Real.log_mul (by linarith) (norm_ne_zero_iff.2 y0)] at a1
      rw [ht, lt_div_iff₀ lq] at a2
      linarith
    refine ((g3 i).2.2 g' ?_).1 v _ s2
    filter_upwards [g2 i, s1] with x ⟨r, r1, r2⟩ ⟨s, t1, t2⟩ using ⟨r, r2, by rwa [sU k x _ _ _ _ (Y.f i).cusp.ne r1 t1]⟩
  · rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hU i]
  · have := (hl k).1 γ γ L _ hL ⟨⟨Y.r, g, Y.x⟩, hY.mono fun v ⟨b, hb, e⟩ => ⟨b, fun i => k1 i v _ (hb i), e⟩, fun σ => ⟨fun i => l i σ, fun i => hl' i σ, rfl⟩⟩ EventuallyEq.rfl
    rw [this]
    exact ⟨fun i => l i τ, fun i => hl' i τ, rfl⟩

end GeneralLinearForms.Proofs₂.ExactTransfers_fin
