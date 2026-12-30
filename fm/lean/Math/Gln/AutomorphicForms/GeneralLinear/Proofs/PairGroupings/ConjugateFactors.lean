import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingConjugateFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem conj_residueCard_cpow_mul_I {k : Type} [Field k] [NumberField k] (v : Pl k) (u : ℝ) :
    conj (qs v (u * I)) = qs v (-(u * I)) := by
  unfold qs
  have h : ((q v : ℝ) : ℂ).arg ≠ Real.pi := by
    have h0 : (0 : ℝ) ≤ q v := by unfold q; positivity
    rw [Complex.arg_ofReal_of_nonneg h0]
    exact Real.pi_pos.ne
  have := Complex.cpow_conj ((q v : ℝ) : ℂ) (-(u * I)) h
  rw [Complex.conj_ofReal] at this
  rw [← this]
  simp

theorem main : NumberFieldPlaces.St_q1 → PairGroupings.MultisetTensorRulesAllFields → PairGroupings.CuspidalPairFactorData := by
  intro hq1 hten Θ hok k _ _ S a b ha hb
  have api := hok.api k
  obtain ⟨H, u, m, hHd, hH0, hE, hcase⟩ := hok.g3 k S a (SatakeSystemBackground.cj b) ha (api.cj S b hb)
  rw [(hten k).cc b] at hE
  obtain ⟨na, hna0, hna⟩ := api.card S a ha
  have cc : ∀ x : Multiset ℂ, (x.map conj).map conj = x := fun x => by simp
  refine ⟨H, u, m, ⟨?_, hHd, hE⟩, ⟨?_, ?_⟩, hH0⟩
  · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro hm v hv
    rcases hcase with ⟨_, hb'⟩ | ⟨h, _⟩
    · have e := congrArg (Multiset.map conj) (hb' v hv)
      simp only [SatakeSystemBackground.cj, SatakeSystemBackground.tw] at e
      rw [cc] at e
      rw [e, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp [conj_residueCard_cpow_mul_I]
    · omega
  · intro hab
    have hab' : EqOff S a (SatakeSystemBackground.cj b) := by
      intro v hv
      simp only [SatakeSystemBackground.cj]
      rw [hab v hv, cc]
    rcases hcase with ⟨hm1, hbtw⟩ | ⟨_, hne⟩
    · refine ⟨hm1, ?_⟩
      have hall : ∀ v ∉ S, qs v (((u * na : ℝ)) * I) = 1 := by
        intro v hv
        have e := hbtw v hv
        rw [← hab' v hv] at e
        have key : ∀ c : ℂ, ((a v).map (· * c)).prod = (a v).prod * c ^ (a v).card := by
          intro c
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
        have hp := congrArg Multiset.prod e
        simp only [SatakeSystemBackground.tw] at hp
        rw [key] at hp
        have hpr : (a v).prod ≠ 0 := by
          intro h0; have := (api.nrm S a ha v hv).1; rw [h0, norm_zero] at this; exact zero_ne_one this
        have hc : qs v (u * I) ^ (a v).card = 1 := (mul_eq_left₀ hpr).mp hp.symm
        rw [hna v hv] at hc
        rw [← hc]
        unfold qs
        rw [← Complex.cpow_nat_mul]
        congr 1
        push_cast; ring
      have h0 := (hq1 k).2.2 S (u * na) hall
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hna0.ne')
    · exact absurd hab' hne

end GeneralLinearForms.Proofs₂.PairGroupingConjugateFactor
