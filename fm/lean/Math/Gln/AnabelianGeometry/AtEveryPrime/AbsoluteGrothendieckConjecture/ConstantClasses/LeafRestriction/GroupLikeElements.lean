import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.GroupLikeElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem rho_mono_atEveryPrime (n : ℕ) (a : padicRationalSpace p s.S.h) (f : s.S.PS) :
    rhoAtEveryPrime s n (s.S.mono a f) = ex ((p : s.G.CC) ^ n * firstGaussVariable₂AtEveryPrime s * s.S.be a)
      (∑ l : Fin s.S.e, (p : s.G.CC) ^ n * s.S.vr' l * transverseGaussVariableAtEveryPrime s l * s.S.up l a) * levelLeafSeriesToPlaneAtEveryPrime s n f := by
  rw [rhoAtEveryPrime, leafRingToPlane_mono]
  simp only [levelSubstScalarAtEveryPrime, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem norm_gaussVariable_eq_one₃_atEveryPrime (i : Fin (M.d + 1 + M.e)) : ‖s.G.θ i‖ = 1 := by
  have h := s.G.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]

theorem prime_pow_mul_natCast_inv_eq_one_atEveryPrime (n : ℕ) : ((p : s.G.CC) ^ n) * (((p ^ n : ℕ) : s.G.CC))⁻¹ = 1 := by
  rw [Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem rh_finitePlaceAddVal_atEveryPrime (F : padicRationalSpace p s.S.h →+ s.G.CC) (n : ℕ) (b : M.B) :
    F (scaledLatticeVector₄AtEveryPrime s n b) = (((p ^ n : ℕ) : s.G.CC))⁻¹ * F (fun i => toV p b (Fin.cast s.O.hh i)) := by
  rw [scaledLatticeVector₄AtEveryPrime, map_inv_natCast_smul F ℚ_[p] s.G.CC, smul_eq_mul]

theorem beta_eq_scaledLatticeVector₂_atEveryPrime (n : ℕ) (b : M.B) : s.β b = (p : s.G.CC) ^ n * firstGaussVariable₂AtEveryPrime s * s.S.be (scaledLatticeVector₄AtEveryPrime s n b) := by
  have ht0 : firstGaussVariable₂AtEveryPrime s ≠ 0 := by
    intro h
    have := norm_gaussVariable_eq_one₃_atEveryPrime s (Fin.castAdd M.e 0)
    rw [← firstGaussVariable₂AtEveryPrime, h, norm_zero] at this
    exact zero_ne_one this
  have hbe : s.S.be (scaledLatticeVector₄AtEveryPrime s n b) = (((p ^ n : ℕ) : s.G.CC))⁻¹ *
      ∑ j, s.S.c j (fun i => toV p b (Fin.cast s.O.hh i)) * s.S.ta j := by
    rw [W4Base.be, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rh_finitePlaceAddVal_atEveryPrime s (s.S.c j), mul_assoc]
  rw [hbe, ← mul_assoc, mul_assoc ((p : s.G.CC) ^ n), mul_comm (firstGaussVariable₂AtEveryPrime s), ← mul_assoc, prime_pow_mul_natCast_inv_eq_one_atEveryPrime s n, one_mul,
    ← (Equiv.sum_comp (finCongr (congrArg (· + 1) s.O.hd).symm) _), Finset.mul_sum, SrcAtEveryPrime.β, beta]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finCongr_apply]
  have hc := s.O.c_eq j (toV p b)
  have ht := s.ta_eq j
  rw [s.io_eq] at hc
  rw [show (fun i => toV p b (Fin.cast s.O.hh i)) = toV p b ∘ Fin.cast s.O.hh from rfl, hc, ht, firstGaussVariable₂AtEveryPrime]
  have h0 : s.G.θ (Fin.castAdd M.e 0) ≠ 0 := ht0
  field_simp

theorem gamma_eq_sum_scaledLatticeVector₂_atEveryPrime (n : ℕ) (b : M.B) :
    s.γ b = ∑ l : Fin s.S.e, (p : s.G.CC) ^ n * s.S.vr' l * transverseGaussVariableAtEveryPrime s l * s.S.up l (scaledLatticeVector₄AtEveryPrime s n b) := by
  rw [← (Equiv.sum_comp (finCongr s.O.he.symm) _), SrcAtEveryPrime.γ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [finCongr_apply, rh_finitePlaceAddVal_atEveryPrime s (s.S.up _)]
  have hu := s.O.up_eq l (toV p b)
  rw [s.io_eq] at hu
  rw [show (fun i => toV p b (Fin.cast s.O.hh i)) = toV p b ∘ Fin.cast s.O.hh from rfl, hu, transverseGaussVariableAtEveryPrime]
  have h1 : Fin.cast s.O.he (Fin.cast s.O.he.symm l) = l := by ext; simp
  rw [h1]
  have h2 := prime_pow_mul_natCast_inv_eq_one_atEveryPrime s n
  linear_combination (-1 : s.G.CC) * (s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l) *
    s.G.io (s.up l (toV p b))) * h2

theorem rho_mono_scaledLatticeVector_atEveryPrime (n : ℕ) (b : M.B) (f : s.S.PS) :
    rhoAtEveryPrime s n (s.S.mono (scaledLatticeVector₄AtEveryPrime s n b) f) = ex (s.β b) (s.γ b) * levelLeafSeriesToPlaneAtEveryPrime s n f := by
  rw [rho_mono_atEveryPrime, beta_eq_scaledLatticeVector₂_atEveryPrime s n, gamma_eq_sum_scaledLatticeVector₂_atEveryPrime s n]

theorem exists_eq_scaledLatticeVector_atEveryPrime {n : ℕ} {a : padicRationalSpace p s.S.h} (ha : a ∈ s.S.lat n) : ∃ b : M.B, a = scaledLatticeVector₄AtEveryPrime s n b := by
  refine ⟨fun j => ⟨(p : ℚ_[p]) ^ n * a (Fin.cast s.O.hh.symm j), ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, Padic.norm_p]
    have h := ha (Fin.cast s.O.hh.symm j)
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc ((p : ℝ)⁻¹) ^ n * ‖a (Fin.cast s.O.hh.symm j)‖ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
  · funext i
    simp only [scaledLatticeVector₄AtEveryPrime, toV, Pi.smul_apply, smul_eq_mul]
    have h1 : Fin.cast s.O.hh.symm (Fin.cast s.O.hh i) = i := by ext; simp
    rw [h1, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_mul]

theorem planeEulerOperator_rho_atEveryPrime {L : LeafData s.S} (Y : leafFunctionData s.S L) (n : ℕ) (x : s.S.Ainf) :
    PlaneEulerOperator (rhoAtEveryPrime s n x) = kC (firstGaussVariable₂AtEveryPrime s) * PowerSeries.X * rhoAtEveryPrime s n (Y.dA n x) :=
  eulerDerivation_rho_eq_rho_dA s.S (levelSubstScalarAtEveryPrime s n) Y n (firstGaussVariable₂AtEveryPrime s) rfl x

end

end AbsoluteGrothendieck.ConstantClassPlane.Rho
