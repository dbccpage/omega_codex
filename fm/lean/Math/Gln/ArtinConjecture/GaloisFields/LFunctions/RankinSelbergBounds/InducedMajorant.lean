import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FiniteFunctionComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.MajorantInequality
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.HalfPlaneGrowth
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.a4d

theorem ArtinGalois.PW.majorantOfRankinSelberg_holds : ArtinGalois.PW.MajorantOfRankinSelberg := by
  unfold ArtinGalois.PW.MajorantOfRankinSelberg ArtinGalois.PW.MajorantBound
  intro hRS _ _ _ _ _ _ _ _ _ k k' L K _ _ _ _ hS T _
  obtain ⟨hconv, C0, g, hgd, hgeq, K₁, hK₁⟩ := hRS K T.B T.sph
  obtain ⟨M, hM0, hM⟩ := g_bound _ hconv g hgeq C0 K₁ hK₁
  set a := ArtinGalois.Pair.cuspFormDatum T.B with ha
  set d : ℕ := dK T with hd
  have hs1 : Summable fun x => ‖ArtinGalois.Pair.term a a 1 x‖ := by
    have := hconv 1 one_pos; simpa using this
  have hsumN : ∀ m, Summable fun x : RamanujanSelberg.Pl K × ℕ => if PrimePowerNorm x = m then cx a x else 0 := by
    intro m
    refine (hs1.mul_left (m : ℝ)).of_nonneg_of_le (fun x => by split_ifs <;> simp [zero_le_cx]) (fun x => ?_)
    rw [norm_term]
    split_ifs with h
    · have hm : (0 : ℝ) < m := by rw [← h]; have := two_le_primePowerNorm x; exact_mod_cast (show 0 < PrimePowerNorm x by omega)
      rw [h, Complex.one_re, Real.rpow_neg_one]
      field_simp
      exact le_refl _
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (zero_le_cx a x) (by positivity))
  refine ⟨0, fun A _ => ⟨max 1 ((d : ℝ) * max C0 1), le_max_left _ _, fun C₁ Tw n gc D => ?_⟩⟩
  intro W c
  have hcC : c.C = max 1 ((d : ℝ) * max C0 1) := rfl
  refine ⟨fun m => (d : ℝ) * grp (cx a) PrimePowerNorm m, d, fun z => g z ^ d, M ^ d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcC]
    exact le_max_of_le_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_right _ _))
  · intro m
    exact majorant T W hsumN m
  · show (d : ℝ) * grp (cx a) PrimePowerNorm 0 = 0
    rw [grp_eq_zero _ _ _ (fun x => by have := two_le_primePowerNorm x; omega), mul_zero]
  · show (d : ℝ) * grp (cx a) PrimePowerNorm 1 = 0
    rw [grp_eq_zero _ _ _ (fun x => by have := two_le_primePowerNorm x; omega), mul_zero]
  · intro z _
    exact (hgd.pow d).analyticAt z
  · intro z hz
    have hϑ : c.ϑ ≤ 1 := by
      unfold Consts.ϑ
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (c.R : ℝ)]
    have hz1 : -1 ≤ z.re := by linarith
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hb := hM z hz1
    rw [norm_pow]
    calc ‖g z‖ ^ d ≤ (M * (1 + ‖z‖) ^ (max C0 1)) ^ d := pow_le_pow_left₀ (norm_nonneg _) hb d
      _ = M ^ d * (1 + ‖z‖) ^ (max C0 1 * d) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖z‖) ^ (max C0 1)), ← Real.rpow_mul (by positivity)]
      _ ≤ M ^ d * (1 + ‖z‖) ^ c.C := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM0 _)
          apply Real.rpow_le_rpow_of_exponent_le h1z
          rw [hcC, mul_comm]
          exact le_max_right _ _
  · intro z hz
    have hsz : Summable fun x => cx a x * (PrimePowerNorm x : ℝ) ^ (-z.re) := by
      have := hconv z.re hz
      simpa [norm_term] using this
    obtain ⟨hs, heq⟩ := regroup (cx a) (zero_le_cx a) PrimePowerNorm (fun x => by have := two_le_primePowerNorm x; omega) z hsz
    refine ⟨(hs.mul_left (d : ℝ)).congr fun m => by ring, ?_⟩
    have hsum_eq : ∑' m : ℕ, (((d : ℝ) * grp (cx a) PrimePowerNorm m : ℝ) : ℂ) * (m : ℂ) ^ (-z) =
        (d : ℂ) * ArtinGalois.Pair.Z a a z := by
      push_cast
      simp_rw [mul_assoc]
      rw [tsum_mul_left, heq]
      congr 1
      unfold ArtinGalois.Pair.Z
      exact tsum_congr fun x => (term_eq a z x).symm
    show g z ^ d = z ^ d * Complex.exp (∑' m : ℕ, (((d : ℝ) * grp (cx a) PrimePowerNorm m : ℝ) : ℂ) * (m : ℂ) ^ (-z))
    rw [hsum_eq, Complex.exp_nat_mul, hgeq z hz, mul_pow]
