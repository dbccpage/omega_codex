import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

namespace PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem lp_co_sub (f g : IteratedPowerSeries D.K) (i j : ℕ) : co (f - g) i j = co f i j - co g i j := by
  simp [co, map_sub]

theorem lp_co_one (i j : ℕ) : co (1 : IteratedPowerSeries D.K) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp only [co, PowerSeries.coeff_one]; split_ifs <;> simp_all

theorem lp_tend_geom {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Tendsto (fun q : ℕ × ℕ => θ ^ (q.1 + q.2)) cofinite (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp ?_
  rw [tendsto_atTop]; intro N
  refine Filter.eventually_cofinite.2 ((Finset.range N ×ˢ Finset.range N).finite_toSet.subset ?_)
  intro q hq; simp only [Set.mem_setOf_eq, not_le] at hq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]; omega

theorem lp_term (b : D.K) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    ‖b ^ i / (i.factorial : D.K)‖ * r ^ i ≤ (r * ‖b‖ / expConvergenceRadius p) ^ i := by
  have hf := AbsoluteGrothendieck.SenFunctionGaussPoints.U.tateAlgebras_lemma27 (K := D.K) p D.norm_p i
  have hom := zero_lt_expConvergenceRadius₂ (p := p)
  rw [norm_div, norm_pow, div_pow, mul_pow, div_mul_eq_mul_div, mul_comm (‖b‖ ^ i)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

theorem br_OP_and_ga_eq_one (n : ℕ) {a : Fin h → ℤ_[p]} (ha : D.InLevelSublattice n a) :
    D.IsConvergentOverSubfield n (D.br a) ∧ D.ga n (D.br a) = 1 ∧ D.ga n (D.br a - 1) < 1 := by
  have hom := zero_lt_expConvergenceRadius₂ (p := p)
  have hr := D.r_pos n; have hρ := D.ρ_pos n
  have h1 : D.r n * ‖D.β a‖ / expConvergenceRadius p < 1 := by rw [div_lt_one hom]; exact ha
  have h2 : D.ρ n * ‖D.γ a‖ / expConvergenceRadius p < 1 := by
    rw [div_lt_one hom]
    calc D.ρ n * ‖D.γ a‖ ≤ D.ρ n * (‖D.cr‖ * ‖D.β a‖) := mul_le_mul_of_nonneg_left (D.dom a) hρ.le
      _ = D.r n * ‖D.β a‖ := by unfold PB.ρ PB.r; ring
      _ < _ := ha
  set θ := max (D.r n * ‖D.β a‖ / expConvergenceRadius p) (D.ρ n * ‖D.γ a‖ / expConvergenceRadius p) with hθ
  have hθ0 : 0 ≤ θ := le_max_of_le_left (by positivity)
  have hθ1 : θ < 1 := max_lt h1 h2
  have hterm : ∀ i j, ‖co (D.br a) i j‖ * D.r n ^ i * D.ρ n ^ j ≤ θ ^ (i + j) := by
    intro i j
    unfold PB.br; rw [co_ex, norm_mul, pow_add]
    have e1 := D.lp_term (D.β a) hr.le i
    have e2 := D.lp_term (D.γ a) hρ.le j
    have f1 : (D.r n * ‖D.β a‖ / expConvergenceRadius p) ^ i ≤ θ ^ i :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) i
    have f2 : (D.ρ n * ‖D.γ a‖ / expConvergenceRadius p) ^ j ≤ θ ^ j :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) j
    calc ‖D.β a ^ i / (i.factorial : D.K)‖ * ‖D.γ a ^ j / (j.factorial : D.K)‖ * D.r n ^ i * D.ρ n ^ j
        = (‖D.β a ^ i / (i.factorial : D.K)‖ * D.r n ^ i) *
            (‖D.γ a ^ j / (j.factorial : D.K)‖ * D.ρ n ^ j) := by ring
      _ ≤ θ ^ i * θ ^ j := mul_le_mul (e1.trans f1) (e2.trans f2) (by positivity) (by positivity)
  refine ⟨⟨squeeze_zero (fun q => by positivity) (fun q => hterm q.1 q.2) (lp_tend_geom hθ0 hθ1), ?_⟩, ?_, ?_⟩
  · intro i j; unfold PB.br; rw [co_ex]
    exact D.F.mul_mem (D.F.div_mem (D.F.pow_mem (D.β_F a) i) (natCast_mem _ _))
      (D.F.div_mem (D.F.pow_mem (D.γ_F a) j) (natCast_mem _ _))
  · unfold PB.ga g2
    have hb : BddAbove (Set.range fun q : ℕ × ℕ => ‖co (D.br a) q.1 q.2‖ * D.r n ^ q.1 * D.ρ n ^ q.2) :=
      ⟨1, by rintro _ ⟨q, rfl⟩; exact (hterm q.1 q.2).trans (pow_le_one₀ hθ0 hθ1.le)⟩
    refine le_antisymm (ciSup_le fun q => (hterm q.1 q.2).trans (pow_le_one₀ hθ0 hθ1.le)) ?_
    refine le_ciSup_of_le hb (0, 0) ?_
    unfold PB.br; simp [co_ex]
  · unfold PB.ga g2
    refine lt_of_le_of_lt (ciSup_le fun q => ?_) hθ1
    rcases q with ⟨i, j⟩
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      rw [D.lp_co_sub, D.lp_co_one]; unfold PB.br; simp [co_ex]; exact hθ0
    · rw [D.lp_co_sub, D.lp_co_one, if_neg hij, sub_zero]
      exact (hterm i j).trans (pow_le_of_le_one hθ0 hθ1.le (by omega))

end PB
end
end AbsoluteGrothendieck.ConstantClassPlane
