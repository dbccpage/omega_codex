import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

theorem rho_mono (n : ℕ) (a : padicRationalSpace p s.S.h) (f : s.S.PS) :
    rho s n (s.S.mono a f) = ex ((p : s.G.CC) ^ n * firstGaussVariable s * s.S.be a)
      (∑ l : Fin s.S.e, (p : s.G.CC) ^ n * s.S.vr' l * upsilonGaussVariable s l * s.S.up l a) * seriesToPlaneHom s n f := by
  rw [rho, leafRingToPlane_mono]
  simp only [substitutionScalars₂, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem norm_gaussVariable_eq_one₂ (i : Fin (M.d + 1 + M.e)) : ‖s.G.θ i‖ = 1 := by
  have h := s.G.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]

theorem pow_mul_natCast_pow_inv (n : ℕ) : ((p : s.G.CC) ^ n) * (((p ^ n : ℕ) : s.G.CC))⁻¹ = 1 := by
  rw [Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem rh_finitePlaceAddVal (F : padicRationalSpace p s.S.h →+ s.G.CC) (n : ℕ) (b : M.B) :
    F (scaledLatticeVector₃ s n b) = (((p ^ n : ℕ) : s.G.CC))⁻¹ * F (fun i => toV p b (Fin.cast s.O.hh i)) := by
  rw [scaledLatticeVector₃, map_inv_natCast_smul F ℚ_[p] s.G.CC, smul_eq_mul]

theorem beta_eq_scaledLatticeVector (n : ℕ) (b : M.B) : s.β b = (p : s.G.CC) ^ n * firstGaussVariable s * s.S.be (scaledLatticeVector₃ s n b) := by
  have ht0 : firstGaussVariable s ≠ 0 := by
    intro h
    have := norm_gaussVariable_eq_one₂ s (Fin.castAdd M.e 0)
    rw [← firstGaussVariable, h, norm_zero] at this
    exact zero_ne_one this
  have hbe : s.S.be (scaledLatticeVector₃ s n b) = (((p ^ n : ℕ) : s.G.CC))⁻¹ *
      ∑ j, s.S.c j (fun i => toV p b (Fin.cast s.O.hh i)) * s.S.ta j := by
    rw [W4Base.be, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rh_finitePlaceAddVal s (s.S.c j), mul_assoc]
  rw [hbe, ← mul_assoc, mul_assoc ((p : s.G.CC) ^ n), mul_comm (firstGaussVariable s), ← mul_assoc, pow_mul_natCast_pow_inv s n, one_mul,
    ← (Equiv.sum_comp (finCongr (congrArg (· + 1) s.O.hd).symm) _), Finset.mul_sum, Src.β, beta]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finCongr_apply]
  have hc := s.O.c_eq j (toV p b)
  have ht := s.ta_eq j
  rw [s.io_eq] at hc
  rw [show (fun i => toV p b (Fin.cast s.O.hh i)) = toV p b ∘ Fin.cast s.O.hh from rfl, hc, ht, firstGaussVariable]
  have h0 : s.G.θ (Fin.castAdd M.e 0) ≠ 0 := ht0
  field_simp

theorem gamma_eq_sum_scaledLatticeVector (n : ℕ) (b : M.B) :
    s.γ b = ∑ l : Fin s.S.e, (p : s.G.CC) ^ n * s.S.vr' l * upsilonGaussVariable s l * s.S.up l (scaledLatticeVector₃ s n b) := by
  rw [← (Equiv.sum_comp (finCongr s.O.he.symm) _), Src.γ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [finCongr_apply, rh_finitePlaceAddVal s (s.S.up _)]
  have hu := s.O.up_eq l (toV p b)
  rw [s.io_eq] at hu
  rw [show (fun i => toV p b (Fin.cast s.O.hh i)) = toV p b ∘ Fin.cast s.O.hh from rfl, hu, upsilonGaussVariable]
  have h1 : Fin.cast s.O.he (Fin.cast s.O.he.symm l) = l := by ext; simp
  rw [h1]
  have h2 := pow_mul_natCast_pow_inv s n
  linear_combination (-1 : s.G.CC) * (s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l) *
    s.G.io (s.up l (toV p b))) * h2

theorem restriction_monomial_scaledLatticeVector (n : ℕ) (b : M.B) (f : s.S.PS) :
    rho s n (s.S.mono (scaledLatticeVector₃ s n b) f) = ex (s.β b) (s.γ b) * seriesToPlaneHom s n f := by
  rw [rho_mono, beta_eq_scaledLatticeVector s n, gamma_eq_sum_scaledLatticeVector s n]

theorem exists_eq_scaledLatticeVector_of_mem_lattice {n : ℕ} {a : padicRationalSpace p s.S.h} (ha : a ∈ s.S.lat n) : ∃ b : M.B, a = scaledLatticeVector₃ s n b := by
  refine ⟨fun j => ⟨(p : ℚ_[p]) ^ n * a (Fin.cast s.O.hh.symm j), ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, Padic.norm_p]
    have h := ha (Fin.cast s.O.hh.symm j)
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc ((p : ℝ)⁻¹) ^ n * ‖a (Fin.cast s.O.hh.symm j)‖ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
  · funext i
    simp only [scaledLatticeVector₃, toV, Pi.smul_apply, smul_eq_mul]
    have h1 : Fin.cast s.O.hh.symm (Fin.cast s.O.hh i) = i := by ext; simp
    rw [h1, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_mul]

theorem eulerOperator_restriction_eq_differential {L : LeafData s.S} (Y : leafFunctionData s.S L) (n : ℕ) (x : s.S.Ainf) :
    PlaneEulerOperator (rho s n x) = kC (firstGaussVariable s) * PowerSeries.X * rho s n (Y.dA n x) :=
  eulerDerivation_rho_eq_rho_dA s.S (substitutionScalars₂ s n) Y n (firstGaussVariable s) rfl x

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho
end
