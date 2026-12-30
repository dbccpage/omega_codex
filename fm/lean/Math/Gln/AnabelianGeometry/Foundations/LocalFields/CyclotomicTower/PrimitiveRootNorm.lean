import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem padicComplex_norm_rootOfUnity {l : ℕ} [Fact l.Prime] {z : ℂ_[l]} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    ‖z‖ = 1 := by
  have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h

theorem G1_A_geom {l : ℕ} [Fact l.Prime] {z : ℂ_[l]} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range k, z ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  calc ‖∑ i ∈ Finset.range k, z ^ i‖ * ‖z - 1‖ ≤ 1 * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖z - 1‖ := one_mul _

theorem G1_A_prim {l : ℕ} [Fact l.Prime] {z w : ℂ_[l]} {n : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) : ‖w - 1‖ = ‖z - 1‖ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
  obtain ⟨j, -, hj⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  apply le_antisymm
  · rw [← hi]; exact G1_A_geom (padicComplex_norm_rootOfUnity hn hz.pow_eq_one).le i
  · rw [← hj]; exact G1_A_geom (padicComplex_norm_rootOfUnity hn hw.pow_eq_one).le j

theorem padicComplex_norm_prime (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (l : ℚ_[l]) := by simp
  rw [this]
  have h2 := PadicComplex.norm_extends' l (l : ℚ_[l])
  exact h2.trans Padic.norm_p

theorem G1_A_pow {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    ‖z - 1‖ ^ (l ^ N * (l - 1)) = (l : ℝ)⁻¹ := by
  have hl := (Fact.out : l.Prime)
  have hpos : 0 < l ^ (N + 1) := pow_pos hl.pos _
  have e := cyclotomic_eq_prod_X_sub_primitiveRoots hz
  have e1 := congrArg (eval 1) e
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at e1
  simp only [eval_sub, eval_X, eval_C] at e1
  have e2 := congrArg norm e1
  rw [norm_prod, padicComplex_norm_prime] at e2
  have e3 : ∀ μ ∈ primitiveRoots (l ^ (N + 1)) ℂ_[l], ‖1 - μ‖ = ‖z - 1‖ := fun μ hμ => by
    rw [norm_sub_rev]
    exact G1_A_prim hpos hz ((mem_primitiveRoots hpos).1 hμ)
  rw [Finset.prod_congr rfl e3, Finset.prod_const, hz.card_primitiveRoots,
    Nat.totient_prime_pow_succ hl] at e2
  exact e2.symm

theorem G1_A_norm {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    ‖z - 1‖ = (l : ℝ) ^ (-(1 / ((l : ℝ) ^ N * (l - 1)))) := by
  have hl := (Fact.out : l.Prime)
  have hφ : l ^ N * (l - 1) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hl.ne_zero) (Nat.sub_ne_zero_of_lt hl.one_lt)
  have h := G1_A_pow N hz
  have hc : ((l ^ N * (l - 1) : ℕ) : ℝ) = (l : ℝ) ^ N * (l - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hl.one_lt.le, Nat.cast_one]
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg (z - 1)) hφ, h, hc,
    Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _), one_div]

end PadicSections.G.SectionDatumSenTheory
