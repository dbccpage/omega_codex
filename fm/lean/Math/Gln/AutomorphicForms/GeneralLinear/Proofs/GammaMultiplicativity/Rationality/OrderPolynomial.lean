import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityOrderPolynomial
open GeneralLinearForms.GammaMultiplicativity

theorem anQ (q : ℝ) (hq : 1 < q) (Q : ℂ[X]) (s : ℂ) : AnalyticAt ℂ (fun s => Q.eval ((q : ℂ) ^ (-s))) s := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  have h1 : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := differentiable_id.neg.const_cpow (Or.inl hq0)
  have h2 : Differentiable ℂ (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) := Q.differentiable.comp h1
  exact h2.analyticAt s

theorem loc (q : ℝ) (B : ℂ → ℂ) (hq : 1 < q) (hB : Differentiable ℂ B) (h0 : B ≠ 0) (x : ℂ) :
    ∃ t ∈ 𝓝 x, ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ s ∈ t, analyticOrderAt B s ≤ analyticOrderAt (fun s => Q.eval ((q : ℂ) ^ (-s))) s := by
  have hne : ¬ ∀ᶠ z in 𝓝 x, B z = 0 := by
    intro h
    apply h0
    have hz : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun z _ => analyticAt_const
    exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hB.analyticAt z) hz h
  have hp := ((hB.analyticAt x).eventually_eq_zero_or_eventually_ne_zero).resolve_left hne
  have htop : analyticOrderAt B x ≠ ⊤ := fun e => hne (analyticOrderAt_eq_top.1 e)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
  rw [eventually_nhdsWithin_iff] at hp
  refine ⟨_, hp, (X - C ((q : ℂ) ^ (-x))) ^ m, pow_ne_zero _ (X_sub_C_ne_zero _), fun s hs => ?_⟩
  by_cases e : s = x
  · subst e
    have ha := anQ q hq (X - C ((q : ℂ) ^ (-s))) s
    have hf : (fun z : ℂ => ((X - C ((q : ℂ) ^ (-s))) ^ m).eval ((q : ℂ) ^ (-z))) =
        (fun z : ℂ => (X - C ((q : ℂ) ^ (-s))).eval ((q : ℂ) ^ (-z))) ^ m := by
      funext z
      simp
    rw [hf, analyticOrderAt_pow ha, ← hm, nsmul_eq_mul]
    have h1 : 1 ≤ analyticOrderAt (fun z : ℂ => (X - C ((q : ℂ) ^ (-s))).eval ((q : ℂ) ^ (-z))) s := by
      rw [ENat.one_le_iff_ne_zero, ha.analyticOrderAt_ne_zero]
      simp
    exact le_mul_of_one_le_right zero_le h1
  · have : B s ≠ 0 := hs e
    rw [(hB.analyticAt s).analyticOrderAt_eq_zero.2 this]
    exact zero_le

theorem main : ExistsPolynomialDominatingOrder := by
  intro q B T hq hB h0 hT
  refine hT.induction_on (p := fun S => ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ s ∈ S,
    analyticOrderAt B s ≤ analyticOrderAt (fun s => Q.eval ((q : ℂ) ^ (-s))) s) ?_ ?_ ?_ ?_
  · exact ⟨1, one_ne_zero, fun s hs => hs.elim⟩
  · rintro S S' hS ⟨Q, hQ, h⟩
    exact ⟨Q, hQ, fun s hs => h s (hS hs)⟩
  · rintro S S' ⟨Q, hQ, h⟩ ⟨Q', hQ', h'⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun s hs => ?_⟩
    have hf : (fun z : ℂ => (Q * Q').eval ((q : ℂ) ^ (-z))) =
        (fun z : ℂ => Q.eval ((q : ℂ) ^ (-z))) * fun z : ℂ => Q'.eval ((q : ℂ) ^ (-z)) := by
      funext z
      simp
    rw [hf, analyticOrderAt_mul (anQ q hq Q s) (anQ q hq Q' s)]
    rcases hs with hs | hs
    · exact (h s hs).trans le_self_add
    · exact (h' s hs).trans le_add_self
  · intro x _
    obtain ⟨t, ht, h⟩ := loc q B hq hB h0 x
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩

end GeneralLinearForms.Proofs₂.RationalityOrderPolynomial
