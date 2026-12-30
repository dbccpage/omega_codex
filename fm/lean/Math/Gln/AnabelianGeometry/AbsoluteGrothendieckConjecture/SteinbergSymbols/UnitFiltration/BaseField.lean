import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.DiscreteValueGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.FiniteExtensions
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_pow_sub_one_le_of_norm_le_one {K : Type} [NormedField K] [IsUltrametricDist K] {z : K} (hz : ‖z‖ ≤ 1) (i : ℕ) :
    ‖z ^ i - 1‖ ≤ ‖z - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  have hs : ‖∑ j ∈ Finset.range i, z ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
  calc ‖z - 1‖ * ‖∑ j ∈ Finset.range i, z ^ j‖ ≤ ‖z - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖z - 1‖ := mul_one _

theorem norm_eq_one_of_isPrimitiveRoot {K : Type} [NormedField K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1

theorem norm_primitiveRoot_pow_sub_one_eq {K : Type} [NormedField K] [IsUltrametricDist K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {i : ℕ} (hi : ¬ p ∣ i) : ‖ζ ^ i - 1‖ = ‖ζ - 1‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine le_antisymm (norm_pow_sub_one_le_of_norm_le_one (norm_eq_one_of_isPrimitiveRoot hζ).le i) ?_
  have hc : i.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hi)
  have hk : IsPrimitiveRoot (ζ ^ i) p := hζ.pow_of_coprime i hc
  obtain ⟨j, -, hj⟩ := hk.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hn : ‖ζ ^ i‖ ≤ 1 := by rw [norm_pow, norm_eq_one_of_isPrimitiveRoot hζ, one_pow]
  calc ‖ζ - 1‖ = ‖(ζ ^ i) ^ j - 1‖ := by rw [hj]
    _ ≤ ‖ζ ^ i - 1‖ := norm_pow_sub_one_le_of_norm_le_one hn j

theorem norm_p_zeta {K : Type} [NormedField K] [IsUltrametricDist K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ‖(p : K)‖ = ‖ζ - 1‖ ^ (p - 1) := by
  have h1 : (p : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    have := congrArg (eval (1 : K)) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2 : ∀ μ ∈ primitiveRoots p K, ‖1 - μ‖ = ‖ζ - 1‖ := by
    intro μ hμ
    have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.out.pos).1 hμ
    obtain ⟨k, hk, hkμ⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    have hk0 : k ≠ 0 := by
      rintro rfl; exact hμ'.ne_one hp.out.one_lt (by rw [← hkμ, pow_zero])
    rw [← hkμ, norm_sub_rev, norm_primitiveRoot_pow_sub_one_eq hζ (fun h => hk0 (Nat.eq_zero_of_dvd_of_lt h hk))]
  rw [h1, norm_prod, Finset.prod_congr rfl h2, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime hp.out]

theorem norm_prime_eq_pow_of_base {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}
    (B : Base p K ρ e ζ) : ‖(p : K)‖ = ρ ^ (e * (p - 1)) := by
  rw [norm_p_zeta B.prim, B.zeta, ← pow_mul]

variable (p) in
theorem unitFiltration_base : BaseStep₂ p := by
  intro h2 E _ ζ hζ
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  have hc : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpn : ‖(p : E)‖ < 1 := by rw [norm_prime_intermediateField_eq_inv]; exact inv_lt_one_of_one_lt₀ hp1
  have hp0 : 0 < ‖(p : E)‖ := by rw [norm_prime_intermediateField_eq_inv]; positivity
  obtain ⟨ρ, h0, h1, hu, hd⟩ := exists_discrete_valueGroup_of_isCompact hc hp0 hpn
  have hz0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  have hz1 : ‖ζ - 1‖ < 1 := by
    have h := norm_p_zeta hζ
    rw [h] at hpn
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by have := hp.out.two_le; omega)).1 hpn
  obtain ⟨n, hn⟩ := hd _ hz0
  have hn0 : 0 < n := by
    rw [hn] at hz1
    have : ρ ^ n < ρ ^ (0 : ℤ) := by rwa [zpow_zero]
    exact (zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1).1 this
  refine ⟨ρ, n.toNat, h2, h0, h1, hu, hd, hc, hpn, hζ, by omega, ?_⟩
  rw [hn, ← zpow_natCast, Int.toNat_of_nonneg hn0.le]

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
