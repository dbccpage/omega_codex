import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.OmegaPowers

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lat_sup_pow {R : Type} [CommRing R] (A B : Ideal R) (k : ℕ) : (A ⊔ B) ^ k ≤ A ^ k ⊔ B := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact le_sup_left
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.1 (ih hx)
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    have e : (x1 + x2) * (y1 + y2) = x1 * y1 + (x1 * y2 + x2 * (y1 + y2)) := by ring
    rw [e]
    refine add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (add_mem ?_ ?_))
    · rw [pow_succ]; exact Ideal.mul_mem_mul hx1 hy1
    · exact B.mul_mem_left _ hy2
    · exact B.mul_mem_right _ hx2

theorem exists_maximal_pow_le_span_p_sup_omegaIdeal_pow (h n j : ℕ) : ∃ c : ℕ,
    padicSeriesMaximalIdeal p h ^ c ≤ Ideal.span {(C (p : ℤ_[p]) : padicIntMvPowerSeries p h)} ⊔ OmegaIdeal p h n ^ j := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ ?_
  · unfold padicSeriesMaximalIdeal
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    · show (X i : padicIntMvPowerSeries p h) ∈ (Ideal.span {(C (p : ℤ_[p]) : padicIntMvPowerSeries p h)} ⊔ OmegaIdeal p h n ^ j).radical
      obtain ⟨u, hu⟩ := omega_pow_eq_X_pow_add_p_mul p h n j i
      have e : (X i : padicIntMvPowerSeries p h) ^ (p ^ n * j) = om p h n i ^ j - (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) * u := by
        rw [hu]; ring
      have hm : (X i : padicIntMvPowerSeries p h) ^ (p ^ n * j) ∈
          Ideal.span {(C (p : ℤ_[p]) : padicIntMvPowerSeries p h)} ⊔ OmegaIdeal p h n ^ j := by
        rw [e]
        exact sub_mem (Ideal.mem_sup_right (Ideal.pow_mem_pow (omega_mem_omegaIdeal p h n i) j))
          (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical hm)
  · unfold padicSeriesMaximalIdeal
    exact Submodule.fg_span ((Set.finite_range _).insert _)

theorem lat_cont {h n j m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))
    (hπ : ∀ f ∈ OmegaIdeal p h n ^ j, π f = 0) :
    ∀ k : ℕ, ∃ k' : ℕ, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k', ∀ a, (p : ℤ_[p]) ^ k ∣ π f a := by
  obtain ⟨c, hc⟩ := exists_maximal_pow_le_span_p_sup_omegaIdeal_pow p h n j
  intro k
  refine ⟨c * k, fun f hf a => ?_⟩
  rw [pow_mul] at hf
  have hf2 := lat_sup_pow _ _ k (Ideal.pow_right_mono hc k hf)
  rw [Ideal.span_singleton_pow] at hf2
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf2
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [map_add, hπ z hz, add_zero, mul_comm, ← map_pow, ← smul_eq_C_mul, map_smul, Pi.smul_apply,
    smul_eq_mul]
  exact Dvd.intro _ rfl

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
