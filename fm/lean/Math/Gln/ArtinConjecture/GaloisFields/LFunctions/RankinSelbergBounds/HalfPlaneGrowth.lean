import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InducedSquareBound
set_option autoImplicit false
open NumberField Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4d
section gen3
variable {K : Type} [Field K] [NumberField K]

lemma term_eq (a : ArtinGalois.Pair.Dat K) (z : ℂ) (x : RamanujanSelberg.Pl K × ℕ) :
    ArtinGalois.Pair.term a a z x = (cx a x : ℂ) * (PrimePowerNorm x : ℂ) ^ (-z) := by
  set q : ℕ := Ideal.absNorm x.1.asIdeal with hq
  have hq2 : 2 ≤ q := two_le_absNorm x.1
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hTq : RamanujanSelberg.q x.1 = (q : ℝ) := rfl
  set n : ℕ := x.2 + 1 with hn
  set A : ℂ := a x.1 n with hA
  have hAA : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set Lq : ℝ := Real.log q with hLq
  have hNx : ((PrimePowerNorm x : ℕ) : ℂ) = (((q : ℝ) ^ n : ℝ) : ℂ) := by simp [PrimePowerNorm, hq, hn]
  have hlog1 : Complex.log ((q : ℝ) : ℂ) = (Lq : ℂ) := (Complex.ofReal_log hqr.le).symm
  have hlog2 : Complex.log ((((q : ℝ) ^ n : ℝ)) : ℂ) = ((n * Lq : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), Real.log_pow]
  have hqn : ((((q : ℝ) ^ n : ℝ)) : ℂ) = Complex.exp ((n * Lq : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (by positivity)]
  have hne1 : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqr.ne'
  have hne2 : ((((q : ℝ) ^ n : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < (q:ℝ) ^ n).ne'
  unfold ArtinGalois.Pair.term cx
  rw [hTq]
  simp only [← hn, ← hA]
  rw [hAA, hNx, Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2, hlog1, hlog2]
  have hnc : ((x.2 : ℂ) + 1) = (n : ℂ) := by rw [hn]; push_cast; ring
  rw [hnc]
  have hsplit : Complex.exp ((Lq : ℂ) * ((n : ℂ) * (1 + z))) =
      Complex.exp ((n * Lq : ℝ) : ℂ) * Complex.exp (((n * Lq : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hneg : Complex.exp (((n * Lq : ℝ) : ℂ) * -z) = (Complex.exp (((n * Lq : ℝ) : ℂ) * z))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hsplit, hneg]
  have hE1 := Complex.exp_ne_zero ((n * Lq : ℝ) : ℂ)
  have hE2 := Complex.exp_ne_zero (((n * Lq : ℝ) : ℂ) * z)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [hn]; omega)
  have hNe : ((PrimePowerNorm x : ℕ) : ℂ) = Complex.exp ((n : ℂ) * (Lq : ℂ)) := by
    rw [hNx, hqn]; push_cast; ring_nf
  push_cast
  rw [hNe, hnc]
  field_simp

end gen3

section gen4
variable {K : Type} [Field K] [NumberField K]

lemma norm_term (a : ArtinGalois.Pair.Dat K) (z : ℂ) (x : RamanujanSelberg.Pl K × ℕ) :
    ‖ArtinGalois.Pair.term a a z x‖ = cx a x * (PrimePowerNorm x : ℝ) ^ (-z.re) := by
  have hN : 0 < PrimePowerNorm x := by have := two_le_primePowerNorm x; omega
  rw [term_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_cx a x),
    Complex.norm_natCast_cpow_of_pos hN]
  simp

lemma g_bound (a : ArtinGalois.Pair.Dat K) (hconv : ArtinGalois.Pair.Conv a) (g : ℂ → ℂ)
    (hgeq : ∀ z : ℂ, 0 < z.re → g z = z * Complex.exp (ArtinGalois.Pair.Z a a z)) (C0 K₁ : ℝ)
    (hK : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ K₁ * (2 + ‖z‖) ^ C0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, -1 ≤ z.re → ‖g z‖ ≤ M * (1 + ‖z‖) ^ (max C0 1) := by
  set C' := max C0 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hs1 : Summable fun x => ‖ArtinGalois.Pair.term a a 1 x‖ := by
    have := hconv 1 one_pos; simpa using this
  set E1 := Real.exp (∑' x, ‖ArtinGalois.Pair.term a a 1 x‖) with hE1
  refine ⟨max (max K₁ 0 * 2 ^ C') E1, le_max_of_le_right (Real.exp_pos _).le, fun z hz => ?_⟩
  have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hpow1 : (1 + ‖z‖) ≤ (1 + ‖z‖) ^ C' := by
    calc (1 + ‖z‖) = (1 + ‖z‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1z hC'1
  have hP : 0 ≤ (1 + ‖z‖) ^ C' := by positivity
  by_cases hre : z.re ≤ 1
  · have h2 : (2 + ‖z‖) ^ C0 ≤ 2 ^ C' * (1 + ‖z‖) ^ C' := by
      calc (2 + ‖z‖) ^ C0 ≤ (2 + ‖z‖) ^ C' :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_max_left _ _)
        _ ≤ (2 * (1 + ‖z‖)) ^ C' := Real.rpow_le_rpow (by positivity) (by linarith [norm_nonneg z]) (by linarith)
        _ = 2 ^ C' * (1 + ‖z‖) ^ C' := Real.mul_rpow (by norm_num) (by positivity)
    calc ‖g z‖ ≤ K₁ * (2 + ‖z‖) ^ C0 := hK z hz hre
      _ ≤ max K₁ 0 * (2 + ‖z‖) ^ C0 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K₁ 0 * (2 ^ C' * (1 + ‖z‖) ^ C') := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = (max K₁ 0 * 2 ^ C') * (1 + ‖z‖) ^ C' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  · rw [not_le] at hre
    have hle : ∀ x, ‖ArtinGalois.Pair.term a a z x‖ ≤ ‖ArtinGalois.Pair.term a a 1 x‖ := by
      intro x
      rw [norm_term, norm_term]
      apply mul_le_mul_of_nonneg_left _ (zero_le_cx a x)
      have hN : (1 : ℝ) ≤ PrimePowerNorm x := by have := two_le_primePowerNorm x; exact_mod_cast (show 1 ≤ PrimePowerNorm x by omega)
      apply Real.rpow_le_rpow_of_exponent_le hN
      simp; linarith
    have hsz : Summable fun x => ‖ArtinGalois.Pair.term a a z x‖ :=
      hs1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    have hZ : ‖ArtinGalois.Pair.Z a a z‖ ≤ ∑' x, ‖ArtinGalois.Pair.term a a 1 x‖ :=
      (norm_tsum_le_tsum_norm hsz).trans (hsz.tsum_le_tsum hle hs1)
    have hexp : ‖Complex.exp (ArtinGalois.Pair.Z a a z)‖ ≤ E1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hZ)
    rw [hgeq z (by linarith), norm_mul]
    calc ‖z‖ * ‖Complex.exp (ArtinGalois.Pair.Z a a z)‖ ≤ (1 + ‖z‖) * E1 :=
          mul_le_mul (by linarith) hexp (norm_nonneg _) (by linarith [norm_nonneg z])
      _ ≤ (1 + ‖z‖) ^ C' * E1 := mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
      _ = E1 * (1 + ‖z‖) ^ C' := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hP

end gen4
end ArtinGaloisProofs.a4d
