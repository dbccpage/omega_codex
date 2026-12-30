import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def realDedekindZetaSum (s : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s)

theorem z_term_eq {s : ℝ} (hs : 1 < s) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (s : ℂ) n =
      (((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [LSeries.term, if_neg hn, Complex.ofReal_mul, Real.rpow_neg (Nat.cast_nonneg n),
      Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rw [div_eq_mul_inv]

theorem z_zeta_eq {s : ℝ} (hs : 1 < s) : dedekindZeta K s = ((realDedekindZetaSum K s : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, realDedekindZetaSum, Complex.ofReal_tsum]
  exact tsum_congr (z_term_eq K hs)

theorem z_tendsto : Tendsto (fun s : ℝ ↦ (s - 1) * realDedekindZetaSum K s) (𝓝[>] 1)
    (𝓝 (dedekindZeta_residue K)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply]
  rw [z_zeta_eq K hs, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem z_nonneg (s : ℝ) (n : ℕ) :
    0 ≤ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
  positivity

theorem z_summable {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ ↦
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
  by_contra hn
  have hmono : ∀ t : ℝ, 1 < t → t ≤ s → realDedekindZetaSum K t = 0 := by
    intro t ht hts
    unfold realDedekindZetaSum
    apply tsum_eq_zero_of_not_summable
    intro hsum
    apply hn
    refine Summable.of_nonneg_of_le (fun n ↦ z_nonneg K s n) (fun n ↦ ?_) hsum
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [Real.zero_rpow (by linarith : -s ≠ 0), Real.zero_rpow (by linarith : -t ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn0) (by linarith)
  have h0 : Tendsto (fun s : ℝ ↦ (s - 1) * realDedekindZetaSum K s) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    rw [hmono t ht.1 ht.2.le, mul_zero]
  exact (dedekindZeta_residue_pos K).ne' (tendsto_nhds_unique (z_tendsto K) h0)

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
