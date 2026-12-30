import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.ProductIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.InversionInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cc_mul (x y : 𝕜) : cc (x * y) = cc x * cc y := by
  unfold cc; apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
theorem cc_ne {x : 𝕜} (h : x ≠ 0) : cc x ≠ 0 := by
  intro e; apply h
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp [cc] at h1 h2
  exact RCLike.ext (by simpa using h1) (by simpa using h2)
theorem modulus_unit_pos₂ (t : 𝕜ˣ) : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _
theorem w_ne (t : 𝕜ˣ) : cc t.val / (‖t.val‖ : ℂ) ≠ 0 :=
  div_ne_zero (cc_ne t.ne_zero) (ofReal_ne_zero.2 (norm_ne_zero_iff.2 t.ne_zero))
theorem archimedeanChar_mul (x : CharacterEntry) (t u : 𝕜ˣ) : ch x (t * u) = ch x t * ch x u := by
  unfold ArchimedeanWhittaker.ch
  have : md (t * u).val = md t.val * md u.val := by simp [md, mul_pow]
  rw [this, Real.log_mul (modulus_unit_pos₂ t).ne' (modulus_unit_pos₂ u).ne', Units.val_mul, cc_mul, norm_mul, ofReal_mul, mul_div_mul_comm, mul_zpow,
    ofReal_add, mul_add, exp_add]
  ring
theorem archimedeanChar_one (x : CharacterEntry) : ch x (1 : 𝕜ˣ) = 1 := by simp [ArchimedeanWhittaker.ch, cc, md]
theorem mp_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]
theorem archimedeanChar_ne_zero (x : CharacterEntry) (t : 𝕜ˣ) : ch x t ≠ 0 := mul_ne_zero (zpow_ne_zero _ (w_ne t)) (exp_ne_zero _)
theorem archimedeanChar_inv (x : CharacterEntry) (t : 𝕜ˣ) : ch x t⁻¹ = (ch x t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← archimedeanChar_mul, inv_mul_cancel, archimedeanChar_one])
theorem archimedeanChar_sub (x y : CharacterEntry) (t : 𝕜ˣ) : ch (x - y) t = ch x t * (ch y t)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (archimedeanChar_ne_zero y t)]
  unfold ArchimedeanWhittaker.ch
  rw [mul_mul_mul_comm, ← zpow_add₀ (w_ne t), ← exp_add, ← add_mul]
  simp
theorem archimedeanChar_neg_one_mul_self (x : CharacterEntry) : ch x (-1 : 𝕜ˣ) * ch x (-1 : 𝕜ˣ) = 1 := by rw [← archimedeanChar_mul]; simp [archimedeanChar_one]

theorem fac (x x' : CharacterEntry) (y : 𝕜ˣ) (A : ℂ) :
    ch x (-y⁻¹) * mp (-y⁻¹ : 𝕜ˣ).val A * (ch x' y * mp y.val (A - 1)) = ch x (-1 : 𝕜ˣ) * ch (x - x') y⁻¹ / md y.val := by
  have e : (-y⁻¹ : 𝕜ˣ) = (-1) * y⁻¹ := by simp
  have m : md (-y⁻¹ : 𝕜ˣ).val = (md y.val)⁻¹ := by simp [md]
  have l : ((md y.val : ℝ) : ℂ) = exp (Real.log (md y.val)) := by rw [← ofReal_exp, Real.exp_log (modulus_unit_pos₂ y)]
  unfold mp
  rw [m, Real.log_inv, e, archimedeanChar_mul, archimedeanChar_sub, archimedeanChar_inv x' y, inv_inv, div_eq_mul_inv, l, ← exp_neg]
  have : exp (A * ((-Real.log (md y.val) : ℝ) : ℂ)) * exp ((A - 1) * (Real.log (md y.val) : ℝ)) = exp (-(Real.log (md y.val) : ℝ)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem IU_const_mul₂ (μ : Measure 𝕜) (c : ℂ) (k : 𝕜ˣ → ℂ) : UnitsIntegral μ (fun t => c * k t) = c * UnitsIntegral μ k := by
  unfold UnitsIntegral; rw [← integral_const_mul]; congr 1; funext t; split_ifs <;> ring

theorem mpF_val (k1d : InducedSpaceStability) (ell1 : SimpleRootIntertwiningIntegral) (brv : SignedSimpleRootBruhat) (hu : UnitsIntegralIsHaar) (μ : Measure 𝕜) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ) (hμ : IsSelfDualMeasure μ)
    (hpq : p.val + 1 = q.val) (hρ : IsNormalizedRadialCutoff μ ρ) (L : List CharacterEntry) (hre : 0 < (L.getD p 0 - L.getD q 0).2.re) (ℓ)
    (hl : IsSimpleRootFunctional μ p q ρ (L.getD p 0 - L.getD q 0) ℓ) (f) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) (N : GL (Fin n) 𝕜) :
    functionalRightTranslate ℓ f (wl n * N) = iL 𝕜 (L.getD p 0 - L.getD q 0) *
      UnitsIntegral μ (fun t => ch (L.getD p 0 - L.getD q 0) t * f (wl n * (ex (single (Fin.rev q) (Fin.rev p) t.val) * N))) := by
  have hR := (k1d 𝕜 n L f f hf hf).2.2.2.2 (wl n * N)
  have h1 := (ell1 𝕜 μ n c p q ρ hμ hpq hρ L hre _ hR).2
  unfold functionalRightTranslate
  rw [hl _ hR.1, h1, mul_assoc]
  congr 1
  rw [← (DescentLeftSide.IU_comp_inv hu μ hμ.1 _).1, ← one_mul (UnitsIntegral μ _), ← archimedeanChar_neg_one_mul_self (𝕜 := 𝕜) (L.getD p 0), mul_assoc, ← IU_const_mul₂]
  congr 1
  unfold UnitsIntegral
  haveI := hμ.1
  have nz : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]; simp
  refine integral_congr_ae (nz.mono fun y hy => ?_)
  beta_reduce
  rw [dif_neg hy]
  obtain ⟨y₁, t, hy₁, ht, htp, htq, hb⟩ := brv 𝕜 n p q (Units.mk0 y hy) hpq
  have e : transpositionMatrix₂ p q * ex (single p q y) * (wl n * N) =
      y₁ * dg t * (wl n * (ex (single (Fin.rev q) (Fin.rev p) ((Units.mk0 y hy)⁻¹ : 𝕜ˣ).val) * N)) := by
    have := congrArg (· * N) hb
    simpa [mul_assoc] using this
  rw [e, hf.2 y₁ t _ hy₁]
  have hne : p ≠ q := fun h => by rw [h] at hpq; omega
  rw [Fintype.prod_eq_mul p q hne (fun i hi => by rw [ht i hi.1 hi.2, archimedeanChar_one]; simp [mp_one])]
  rw [htp, htq]
  have hA : ((n : ℂ) - 1) / 2 - (q.val : ℂ) = ((n : ℂ) - 1) / 2 - (p.val : ℂ) - 1 := by rw [← hpq]; push_cast; ring
  rw [hA, fac]
  simp only [Units.val_mk0]
  ring

end GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
