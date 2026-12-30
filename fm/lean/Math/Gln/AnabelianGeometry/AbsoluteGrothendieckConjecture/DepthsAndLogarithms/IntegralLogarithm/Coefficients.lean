import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂

variable (p : ℕ) [Fact p.Prime]

theorem exists_succ_mul_eq_prime_pow (d : ℕ) : ∃ c : ℤ_[p], ((d + 1 : ℕ) : ℤ_[p]) * c = (p : ℤ_[p]) ^ d := by
  have hp : p.Prime := Fact.out
  have hn : d + 1 ≠ 0 := Nat.succ_ne_zero d
  have h1 := Nat.ordProj_mul_ordCompl_eq_self (d + 1) p
  have cop := Nat.coprime_ordCompl hp hn
  have hle := Nat.ordProj_le p hn
  have hlt : (d + 1).factorization p < p ^ (d + 1).factorization p := Nat.lt_pow_self hp.one_lt
  have hv : (d + 1).factorization p ≤ d := by omega
  have hu : IsUnit (((d + 1) / p ^ (d + 1).factorization p : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨(p : ℤ_[p]) ^ (d - (d + 1).factorization p) * w, ?_⟩
  have key : (((p ^ (d + 1).factorization p * ((d + 1) / p ^ (d + 1).factorization p) : ℕ)
      : ℤ_[p])) * ((p : ℤ_[p]) ^ (d - (d + 1).factorization p) * w) = (p : ℤ_[p]) ^ d := by
    rw [Nat.cast_mul]
    calc ((p ^ (d + 1).factorization p : ℕ) : ℤ_[p]) *
          (((d + 1) / p ^ (d + 1).factorization p : ℕ) : ℤ_[p]) *
          ((p : ℤ_[p]) ^ (d - (d + 1).factorization p) * w)
        = (p : ℤ_[p]) ^ (d + 1).factorization p * (p : ℤ_[p]) ^ (d - (d + 1).factorization p) *
          ((((d + 1) / p ^ (d + 1).factorization p : ℕ) : ℤ_[p]) * w) := by push_cast; ring
      _ = (p : ℤ_[p]) ^ d := by rw [hw, mul_one, ← pow_add, Nat.add_sub_cancel' hv]
  rwa [h1] at key

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
