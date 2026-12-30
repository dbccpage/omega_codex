import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_pow_sub_one_le_norm_sub_one₂ {z : K} (hz : ‖z‖ ≤ 1) (i : ℕ) : ‖z ^ i - 1‖ ≤ ‖z - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  have hs : ‖∑ j ∈ Finset.range i, z ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
  calc ‖z - 1‖ * ‖∑ j ∈ Finset.range i, z ^ j‖ ≤ ‖z - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖z - 1‖ := mul_one _

theorem norm_primitiveRoot_prime_eq_one {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1

theorem norm_primitiveRoot_pow_sub_one_of_not_dvd {ζ : K} (hζ : IsPrimitiveRoot ζ p) {i : ℕ} (hi : ¬ p ∣ i) :
    ‖ζ ^ i - 1‖ = ‖ζ - 1‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine le_antisymm (norm_pow_sub_one_le_norm_sub_one₂ (norm_primitiveRoot_prime_eq_one hζ).le i) ?_
  have hc : i.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hi)
  have hk : IsPrimitiveRoot (ζ ^ i) p := hζ.pow_of_coprime i hc
  obtain ⟨j, -, hj⟩ := hk.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hn : ‖ζ ^ i‖ ≤ 1 := by rw [norm_pow, norm_primitiveRoot_prime_eq_one hζ, one_pow]
  calc ‖ζ - 1‖ = ‖(ζ ^ i) ^ j - 1‖ := by rw [hj]
    _ ≤ ‖ζ ^ i - 1‖ := norm_pow_sub_one_le_norm_sub_one₂ hn j

theorem pow_sub_one_eq_prod_sub_primitiveRoot_pow {ζ : K} (hζ : IsPrimitiveRoot ζ p) (s : K) :
    s ^ p - 1 = ∏ i ∈ Finset.range p, (s - ζ ^ i) := by
  have h := congrArg (eval s) (X_pow_sub_C_eq_prod hζ hp.out.pos (one_pow p) : X ^ p - C (1 : K) = _)
  simpa [eval_prod] using h

theorem norm_natCast_prime_eq_pow_mul_pred {ρ : ℝ} {e : ℕ} {ζ : K} (B : Base p K ρ e ζ) : ‖(p : K)‖ = ρ ^ (e * (p - 1)) := by
  have h1 : (p : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    have := congrArg (eval (1 : K)) (cyclotomic_eq_prod_X_sub_primitiveRoots B.prim)
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2 : ∀ μ ∈ primitiveRoots p K, ‖1 - μ‖ = ρ ^ e := by
    intro μ hμ
    have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.out.pos).1 hμ
    obtain ⟨k, hk, hkμ⟩ := B.prim.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    have hk0 : k ≠ 0 := by
      rintro rfl; exact hμ'.ne_one hp.out.one_lt (by rw [← hkμ, pow_zero])
    rw [← hkμ, norm_sub_rev, norm_primitiveRoot_pow_sub_one_of_not_dvd B.prim (fun h => hk0 (Nat.eq_zero_of_dvd_of_lt h hk)),
      B.zeta]
  rw [h1, norm_prod, Finset.prod_congr rfl h2, Finset.prod_const, B.prim.card_primitiveRoots,
    Nat.totient_prime hp.out, ← pow_mul]

theorem natCast_prime_ne_zero_of_base {ρ : ℝ} {e : ℕ} {ζ : K} (B : Base p K ρ e ζ) : (p : K) ≠ 0 := by
  intro h
  have := norm_natCast_prime_eq_pow_mul_pred B
  rw [h, norm_zero] at this
  exact (pow_pos B.pos _).ne' this.symm

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
