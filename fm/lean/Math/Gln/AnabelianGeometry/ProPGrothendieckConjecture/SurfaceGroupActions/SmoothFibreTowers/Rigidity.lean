import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
theorem rig_sz {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) : ∀ᶠ n in atTop, HasSizeAtMost S n :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_all.2 fun _ => eventually_ge_atTop _))
theorem j_rig : A.ST → ChowFormLimitsAgree → PeriodRigidity := by
  intro st lcs p _ _ Q G _ _ _ _ _ _ _ g h r x hp ly S S' F F' d e c c'
  have hn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  obtain ⟨k, _, _, _, _, _, l, hl, -⟩ := st p ℂ_[p] hn ℕ (hyperfilter ℕ) ⟨id, Nat.hyperfilter_le_atTop⟩
  obtain ⟨n, s, s'⟩ := ((rig_sz S).and (rig_sz S')).exists
  have d' : Dim p (S'.CocycleValueSpan r.ker x) := fun m ζ z o => by
    have zi : ζ⁻¹ ∈ PrimePowerTorsionTuples p m := fun i => by rw [Pi.inv_apply, inv_pow, z i, inv_one]
    rw [← e m ζ z, ← e m _ zi]; exact d m ζ z o
  have w := lcs p Q G g h r x hp ly k ℕ ℕ _ _ l l (fun _ => S) (fun _ => S') (fun _ => F) (fun _ => F') n hl hl (fun _ => ⟨s, d, c⟩) (fun _ => ⟨s', d', c'⟩)
    (fun m ζ z => by simp only [e m ζ z])
  simp only [hl.2.1, ← map_mul, (algebraMap ℂ_[p] k).injective.eq_iff] at w
  obtain ⟨-, -, -, -, -, -, -, ⟨a, ha⟩, -⟩ := c
  obtain ⟨-, -, -, -, -, -, -, ⟨b, hb⟩, -⟩ := c'
  have a0 : F.coeff a ≠ 0 := fun z => by simp [z] at ha
  have b0 : F'.coeff b ≠ 0 := fun z => by simp [z] at hb
  have q : F' = (F'.coeff a / F.coeff a) • F := by
    ext u
    rw [CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm, w a u, mul_comm]
  refine ⟨_, fun z => b0 ?_, q⟩
  rw [q, z, zero_smul, CompatibilityTheory.MvPolynomial.coeff_zero]
end ProPGrothendieck.SurfaceActionLimitTower.J
