import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.GeometricTerms
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean

theorem rpow_poly (K₁ A c Bv : ℝ) (hBv : 0 ≤ Bv) (z : ℂ) (hz : |z.re| ≤ Bv) (v : ℝ)
    (hv : v ≤ K₁ * (c * (1 + ‖z‖)) ^ A) :
    v ≤ |K₁| * |c| ^ A * (1 + Bv) ^ ⌈|A|⌉₊ * (1 + |z.im|) ^ ⌈|A|⌉₊ := by
  have hy1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hy2 : 1 + ‖z‖ ≤ (1 + Bv) * (1 + |z.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im z; nlinarith [abs_nonneg z.im]
  have h1 : v ≤ |K₁| * (|c| ^ A * (1 + ‖z‖) ^ A) := by
    refine hv.trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow _ _).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ‖z‖), Real.mul_rpow (abs_nonneg _) (by linarith)]
  have h2 : (1 + ‖z‖) ^ A ≤ ((1 + Bv) * (1 + |z.im|)) ^ ⌈|A|⌉₊ := by
    calc (1 + ‖z‖) ^ A ≤ (1 + ‖z‖) ^ ((⌈|A|⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 ((le_abs_self A).trans (Nat.le_ceil _))
      _ = (1 + ‖z‖) ^ ⌈|A|⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((1 + Bv) * (1 + |z.im|)) ^ ⌈|A|⌉₊ := pow_le_pow_left₀ (by linarith) hy2 _
  calc v ≤ |K₁| * (|c| ^ A * (1 + ‖z‖) ^ A) := h1
    _ ≤ |K₁| * (|c| ^ A * ((1 + Bv) * (1 + |z.im|)) ^ ⌈|A|⌉₊) := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

theorem pow_rpow_eq_rpow_mul (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (s : ℝ) : (t ^ N) ^ s = t ^ ((N : ℝ) * s) :=
  (Real.rpow_natCast_mul ht N s).symm

theorem final_exp (t : ℝ) (ht : 1 ≤ t) (N : ℕ) (hN : 3 ≤ N) (O M' r Bv w nn CC Q c₁ c₂ : ℝ)
    (hM' : 3 * |O| + 3 ≤ M') (hr : 0 ≤ r) (hw : w = |O| + M') (hBv : Bv = 5 * (|O| + (r + 2) * (2 + w)) + 5)
    (hnn : 0 ≤ nn) (hCC : 0 ≤ CC) (hQ : 0 ≤ Q) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    c₁ * (nn * CC * (t ^ N) ^ O * t ^ (-((N : ℝ) - 1) * M')) +
      c₂ * (Q * (t ^ N) ^ ((r + 1) * Bv)) *
        ((nn * CC * (t ^ N) ^ O * t ^ (-((N : ℝ) - 1) * M')) * ((t ^ N) ^ (r + 6 / 5)) ^ (-(Bv - 1 - 1 / 2 - w)) +
          ((t ^ N) ^ (r + 6 / 5)) ^ (-(Bv - 1 - 1 / 2))) ≤
      (c₁ * nn * CC + c₂ * Q * (nn * CC + 1)) * t ^ (-1 : ℝ) := by
  have ht0 : 0 ≤ t := by linarith
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hO := abs_nonneg O
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  simp only [pow_rpow_eq_rpow_mul t ht0]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  have e1 : (N : ℝ) * O + -((N : ℝ) - 1) * M' ≤ -1 := by
    have : (N : ℝ) * O ≤ N * |O| := mul_le_mul_of_nonneg_left (le_abs_self O) (by linarith)
    nlinarith
  have e1' : (N : ℝ) * O + -((N : ℝ) - 1) * M' ≤ N * |O| := by
    have : (N : ℝ) * O ≤ N * |O| := mul_le_mul_of_nonneg_left (le_abs_self O) (by linarith)
    nlinarith
  have hk1 : (r + 6 / 5) * (3 / 2 + w) ≤ (r + 2) * (2 + w) := by nlinarith
  have e2 : (N : ℝ) * ((r + 1) * Bv) + ((N : ℝ) * O + -((N : ℝ) - 1) * M') +
      (N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w)) ≤ -1 := by
    have : (r + 1) * Bv + (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w)) = -Bv / 5 + (r + 6 / 5) * (3 / 2 + w) := by ring
    have h3 : -Bv / 5 + (r + 6 / 5) * (3 / 2 + w) + |O| ≤ -1 := by rw [hBv]; nlinarith
    have h4 : (N : ℝ) * ((r + 1) * Bv) + (N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w)) =
        N * (-Bv / 5 + (r + 6 / 5) * (3 / 2 + w)) := by rw [← this]; ring
    nlinarith
  have e3 : (N : ℝ) * ((r + 1) * Bv) + (N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2)) ≤ -1 := by
    have h3 : -Bv / 5 + (r + 6 / 5) * (3 / 2) ≤ -1 := by rw [hBv]; nlinarith
    have h4 : (N : ℝ) * ((r + 1) * Bv) + (N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2)) =
        N * (-Bv / 5 + (r + 6 / 5) * (3 / 2)) := by ring
    nlinarith
  have p1 : t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M') ≤ t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le ht e1
  have p2 : t ^ ((N : ℝ) * ((r + 1) * Bv)) * (t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M') *
      t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w)))) ≤ t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have p3 : t ^ ((N : ℝ) * ((r + 1) * Bv)) * t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2))) ≤ t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have q0 : 0 ≤ t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M') := by positivity
  calc c₁ * (nn * CC * t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M')) +
        c₂ * (Q * t ^ ((N : ℝ) * ((r + 1) * Bv))) *
          (nn * CC * t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M') *
              t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w))) +
            t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2))))
      = c₁ * nn * CC * (t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M')) +
        c₂ * Q * nn * CC * (t ^ ((N : ℝ) * ((r + 1) * Bv)) * (t ^ ((N : ℝ) * O) * t ^ (-((N : ℝ) - 1) * M') *
          t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2 - w))))) +
        c₂ * Q * (t ^ ((N : ℝ) * ((r + 1) * Bv)) * t ^ ((N : ℝ) * (r + 6 / 5) * (-(Bv - 1 - 1 / 2)))) := by ring
    _ ≤ c₁ * nn * CC * t ^ (-1 : ℝ) + c₂ * Q * nn * CC * t ^ (-1 : ℝ) + c₂ * Q * t ^ (-1 : ℝ) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.SpectralSideMean
