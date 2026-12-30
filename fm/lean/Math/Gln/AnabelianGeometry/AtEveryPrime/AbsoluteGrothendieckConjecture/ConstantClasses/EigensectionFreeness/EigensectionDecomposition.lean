import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.EigensectionDecomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Basis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem exists_generator_ode_solutions_atEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (b : D.K) : ∃ G : IteratedPowerSeries D.K, ∀ f ∈ frAAtEveryPrime D n,
    PlaneEulerOperator f = (1 + kC b * PowerSeries.X) * f → ∃ c : TT D.K (D.ρ n), f = PowerSeries.C (c : PowerSeries D.K) * G := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  by_cases hb : ∃ a ∈ Ξ, ‖b - D.β a‖ * D.r n < expConvergenceRadius p
  · obtain ⟨a0, ha0, hb⟩ := hb
    refine ⟨D.br a0 * (PowerSeries.X * ex (b - D.β a0) 0), fun f hf hE => ?_⟩
    obtain ⟨c, hfc, hc⟩ := components_of_euler_equation_solution_atEveryPrime D hΞ b ((fr_mem_atEveryPrime _ _ _).1 hf) hE
    refine ⟨⟨c a0, (fr_TT_iff (D.ρ_pos n) _).2 (hc a0 ha0).1⟩, ?_⟩
    rw [hfc, Finset.sum_eq_single_of_mem a0 ha0]
    · ring
    · intro a ha h0
      rcases (hc a ha).2 with h1 | h1
      · rw [h1, map_zero, mul_zero, mul_zero]
      · refine absurd (D.Xi_sep hΞ a ha a0 ha0 ?_) h0
        have e : D.β (a - a0) = (b - D.β a0) + -(b - D.β a) := by
          rw [sub_eq_add_neg, (D.β_add _ _).1, (D.β_neg _).1]; ring
        have h2 := IsUltrametricDist.norm_add_le_max (b - D.β a0) (-(b - D.β a))
        rw [← e, norm_neg] at h2
        rw [mul_comm]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (D.r_pos n).le) ?_
        rcases max_choice ‖b - D.β a0‖ ‖b - D.β a‖ with h3 | h3 <;> rw [h3] <;> assumption
  · refine ⟨0, fun f hf hE => ⟨0, ?_⟩⟩
    obtain ⟨c, hfc, hc⟩ := components_of_euler_equation_solution_atEveryPrime D hΞ b ((fr_mem_atEveryPrime _ _ _).1 hf) hE
    rw [hfc, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [(hc a ha).2.resolve_right fun h1 => hb ⟨a, ha, h1⟩, map_zero, mul_zero, mul_zero]
variable (D : PlaneClassDataAtEveryPrime p h R)

theorem fr_d_TT_atEveryPrime {n : ℕ} (f : TT D.K (D.ρ n)) (w : Fin R → IteratedPowerSeries D.K) :
    D.d (f • w) = PowerSeries.C (f : PowerSeries D.K) * D.d w := by
  rw [fr_smul_atEveryPrime]; exact fr_d_smul _ _

theorem fr_dec_atEveryPrime (n : ℕ) (y : D.K) : ∃ z ∈ frEAtEveryPrime D n y False, (z = 0 ∨ D.d z ≠ 0) ∧ ∀ w ∈ frEAtEveryPrime D n y False,
    ∃ (f : TT D.K (D.ρ n)) (κ : Fin R → IteratedPowerSeries D.K), κ ∈ frEAtEveryPrime D n y True ∧ w = κ + f • z := by
  obtain ⟨G, hG⟩ := exists_generator_ode_solutions_atEveryPrime D.toPBAtEveryPrime n y
  have := fr_TT_pid_atEveryPrime D.toPBAtEveryPrime n
  let I : Ideal (TT D.K (D.ρ n)) :=
    { carrier := {c | ∃ w ∈ frEAtEveryPrime D n y False, D.d w = PowerSeries.C (c : PowerSeries D.K) * G}
      zero_mem' := ⟨0, zero_mem _, by simp [PlaneClassDataAtEveryPrime.d, fr_d_zero]⟩
      add_mem' := fun ⟨v, hv, e1⟩ ⟨w, hw, e2⟩ => ⟨v + w, add_mem hv hw, by
        unfold PlaneClassDataAtEveryPrime.d at e1 e2 ⊢
        rw [fr_d_add, e1, e2]; simp [add_mul]⟩
      smul_mem' := fun f c ⟨v, hv, e1⟩ => ⟨f • v, Submodule.smul_mem _ _ hv, by
        rw [fr_d_TT_atEveryPrime, e1]; simp [mul_assoc]⟩ }
  obtain ⟨c0, hc0⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨z, hz, e0⟩ : c0 ∈ I := hc0 ▸ Submodule.mem_span_singleton_self c0
  have key : ∀ w ∈ frEAtEveryPrime D n y False, ∃ f : TT D.K (D.ρ n), D.d w = PowerSeries.C (f : PowerSeries D.K) * D.d z := by
    intro w hw
    obtain ⟨c, hc⟩ := hG _ (fr_d_A_atEveryPrime D hw.1) (Ep_d_of_eigP₂_atEveryPrime D hw.2.1)
    have h1 : c ∈ I := ⟨w, hw, hc⟩
    rw [hc0] at h1
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨f, by rw [hc, e0]; simp [mul_assoc]⟩
  by_cases h0 : D.d z = 0
  · refine ⟨0, zero_mem _, Or.inl rfl, fun w hw => ⟨0, w, ⟨hw.1, hw.2.1, fun _ => ?_⟩, by simp⟩⟩
    obtain ⟨f, hf⟩ := key w hw
    rw [hf, h0, mul_zero]
  · refine ⟨z, hz, Or.inr h0, fun w hw => ?_⟩
    obtain ⟨f, hf⟩ := key w hw
    have h1 := add_mem hw (Submodule.smul_mem _ (-f) hz)
    refine ⟨f, w + (-f) • z, ⟨h1.1, h1.2.1, fun _ => ?_⟩, by simp⟩
    have h2 : D.d (w + (-f) • z) = D.d w + D.d ((-f) • z) := fr_d_add _ _
    rw [h2, fr_d_TT_atEveryPrime, hf]; simp

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
