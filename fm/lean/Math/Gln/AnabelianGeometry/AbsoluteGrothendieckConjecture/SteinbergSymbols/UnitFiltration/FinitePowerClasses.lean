import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.DivisibleLevels
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}

theorem zsmul_powerClass_eq_emod_nsmul (w : UnitsModPowers K p) (n : ℤ) : n • w = ((n % p).toNat : ℕ) • w := by
  have hpw : (p : ℤ) • w = 0 := by rw [natCast_zsmul]; exact nsmul_self _
  have hk0 : 0 ≤ n % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
  have hm : ∀ m : ℤ, ((p : ℤ) * m) • w = 0 := fun m => by
    rw [mul_comm, mul_zsmul, hpw, zsmul_zero]
  rw [← natCast_zsmul, Int.toNat_of_nonneg hk0]
  conv_lhs => rw [← Int.mul_ediv_add_emod n p]
  rw [add_zsmul, hm, zero_add]

theorem finite_powerClasses_of_filtrationPartB (B : Base p K ρ e ζ) (F : FilB p K ρ e) : Finite (UnitsModPowers K p) := by
  obtain ⟨π, hπ⟩ := B.unif
  have hπ0 : π ≠ 0 := by rintro rfl; rw [norm_zero] at hπ; exact B.pos.ne hπ
  have hδ : 0 < ρ ^ (p * e + 1) := pow_pos B.pos _
  have hLC : LC K p (ρ ^ (p * e + 1)) := ⟨hδ, pow_lt_one₀ B.pos.le B.lt (by omega), fun _ h => cl_top F h⟩
  have hS : IsCompact (Metric.sphere (0 : K) 1) :=
    B.cpt.of_isClosed_subset Metric.isClosed_sphere Metric.sphere_subset_closedBall
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun x : Metric.sphere (0 : K) 1 => Metric.ball (x : K) (ρ ^ (p * e + 1)))
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self hδ⟩)
  let g : Fin p × t → UnitsModPowers K p := fun q => (q.1 : ℕ) • cl p π + cl p (q.2.1 : K)
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨y, hy, rfl⟩ := cl_surj w
    obtain ⟨n, hn⟩ := B.disc y hy
    have hu : ‖y / π ^ n‖ = 1 := by
      rw [norm_div, norm_zpow, hπ, hn, div_self (zpow_pos B.pos n).ne']
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (mem_sphere_zero_iff_norm.2 hu))
    have hi1 : ‖(i : K)‖ = 1 := mem_sphere_zero_iff_norm.1 i.2
    have hi0 : (i : K) ≠ 0 := by intro h; rw [h, norm_zero] at hi1; exact zero_ne_one hi1
    rw [Metric.mem_ball, dist_eq_norm] at hyi
    obtain ⟨-, hcl⟩ := cl_near hLC hi0 (x := y / π ^ n) (by rw [hi1, mul_one]; exact hyi.le)
    have hkp : n % p < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp.out.pos)
    have hk0 : 0 ≤ n % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    refine ⟨(⟨(n % p).toNat, by omega⟩, ⟨i, hi⟩), ?_⟩
    have e1 : y = π ^ n * (y / π ^ n) := by field_simp
    show ((n % p).toNat : ℕ) • cl p π + cl p (i : K) = cl p y
    rw [e1, cl_mul (zpow_ne_zero _ hπ0) (div_ne_zero hy (zpow_ne_zero _ hπ0)), cl_zpow, ← hcl,
      zsmul_powerClass_eq_emod_nsmul]
  exact Finite.of_surjective g hg

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
