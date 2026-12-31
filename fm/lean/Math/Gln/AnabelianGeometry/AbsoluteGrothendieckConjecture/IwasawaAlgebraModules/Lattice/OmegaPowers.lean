import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lat_p_nonunit (h : ℕ) : ((p : ℕ) : padicIntMvPowerSeries p h) ∈ nonunits (padicIntMvPowerSeries p h) := by
  intro hu
  have h1 := hu.map (constantCoeff : padicIntMvPowerSeries p h →+* ℤ_[p])
  rw [map_natCast] at h1
  exact PadicInt.p_nonunit h1

theorem omega_mem_omegaIdeal (h n : ℕ) (i : Fin h) : om p h n i ∈ OmegaIdeal p h n :=
  Ideal.subset_span (Set.mem_range_self i)

theorem omega_pow_eq_X_pow_add_p_mul (h n j : ℕ) (i : Fin h) :
    ∃ u : padicIntMvPowerSeries p h, om p h n i ^ j = X i ^ (p ^ n * j) + (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) * u := by
  have : CharP (padicIntMvPowerSeries p h ⧸ Ideal.span {((p : ℕ) : padicIntMvPowerSeries p h)}) p :=
    CharP.quotient _ p (lat_p_nonunit p h)
  have hmk : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : padicIntMvPowerSeries p h)}) (om p h n i ^ j) =
      Ideal.Quotient.mk _ (X i ^ (p ^ n * j)) := by
    simp only [om, map_pow, map_sub, map_add, map_one]
    rw [add_pow_char_pow, one_pow, add_sub_cancel_left, ← pow_mul]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmk
  obtain ⟨u, hu⟩ := hmk
  refine ⟨u, ?_⟩
  rw [map_natCast C p]
  linear_combination hu

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
