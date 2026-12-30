import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.EdgesAndDisc

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

theorem inv_of_C1 (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] (μ0 : ℝ) (m k r : ℕ) (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m)
    (hC1 : almostInvariantAreLow p CC μ0 m k r) : AuxiliaryStatement₂ p CC μ0 m k r := by
  intro S W hpC hIP H hH ε hε0 hε1
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  obtain ⟨e, he⟩ := hIP H hH ε hε0 hε1
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hp0 hε1
  have hεN : ε ^ p ^ (e + d) ≤ (p : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one hε0.le hε1.le
      ((Nat.le_add_left d e).trans (Nat.lt_pow_self hp.one_lt).le)).trans hd.le
  obtain ⟨ε', hε', hroot⟩ := inv_eps hp0.le (inv_lt_one_of_one_lt₀ hp1) (N := p ^ (e + d))
    (pow_ne_zero _ hp.ne_zero)
  refine ⟨ε', hε', fun a => ?_⟩
  obtain ⟨n1, ha, hip⟩ := he a
  choose b hb using fun i : Fin m => S.exists_pow_small₂ i.succ _ (mul_pos hp0 (S.ρ_pos i.succ 0))
  refine ⟨inv_Low W.toTw0 a n1 (p ^ (e + d)), n1 + Finset.univ.sup b, n1, ?_, ?_, ?_, ?_⟩
  · intro z hz hza hn κ f hκ hf hσ
    obtain ⟨h1, h2, h3, g, hg, h4⟩ := hC1 S W.toTw1 H ε e a n1 hpC hε0 hε1 ha hip z hza hn κ f hκ hf
      (fun σ hσ' => by rw [← W.symmetry_tau]; exact hσ σ hσ')
    refine ⟨h1, h2, h3, g ^ p ^ d, pow_mem hg _, ?_⟩
    have h5 := inv_raise h3 h4 (inv_le_one_of_one_le₀ hp1.le) (p ^ d)
    rw [← pow_mul, ← pow_add] at h5
    exact h5
  · rintro z f f' ⟨h1, h2, h3, g, hg, h4⟩ hf' hff
    refine ⟨h1, h2, hf', g, hg, inv_perturb (F := (W.fd z).Ψ) hp ?_ _ hε0.le hεN h3 hf' hff h4⟩
    rw [← map_natCast (algebraMap CC _), norm_algebraMap', hpC]
  · intro z i hi z' h f hz' hL
    exact inv_c3 hSb hIn W.toTw2 hp hpC (e + d) hroot ha (b := Finset.univ.sup b)
      (fun i n t ht => hb i n t (le_trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) n) ht))
      z i hi z' h f hz' hL
  · intro z' hz'
    exact inv_c4 hSb hIn W.toTw2 hp hpC (e + d) hroot ha z' hz'

end
end AbsoluteGrothendieck.DifferentialModuleFamily
