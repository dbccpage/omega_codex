import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Holomorphy
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

section Del
variable {CC : Type} [Field CC] [CharZero CC]

omit [CharZero CC] in
theorem omf_del_comm (q : ℕ) (f : PowerSeries CC) : auxiliaryForm q (eulerInverse f) = eulerInverse (auxiliaryForm q f) := by
  ext n
  simp only [auxiliaryForm, eulerInverse, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  ring

theorem del_der {f : PowerSeries CC} (hf : PowerSeries.constantCoeff f = 0) :
    eulerInverse (PowerSeries.X * PowerSeries.derivative (R := CC) f) = f := by
  ext n
  rw [eulerInverse, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [hf]
  · have h : ((n : CC) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ]
    field_simp

theorem omf_evH_eq_evH_sub_rescale {h : ℕ} (io : ℂ_[p] →+* CC) (t : Fin h → CC) (F : padicComplexPowerSeries p h) :
    auxiliaryForm p (lineEvalRingHom io t F) = lineEvalRingHom io t (F - C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) F) := by
  rw [map_sub, map_mul, lineEvalRingHom_C, ev_rescale, map_inv₀, map_natCast, auxiliaryForm]

variable (io : ℂ_[p] →+* CC) {t : Fin (d + 1 + e) → CC} (hu : ∀ l, t (Fin.natAdd (d + 1) l) = 0)
include hu

theorem ev_der' (F : padicComplexPowerSeries p (d + 1 + e)) : PowerSeries.derivative (R := CC) (lineEvalRingHom io t F) =
    ∑ j : Fin (d + 1), PowerSeries.C (t (Fin.castAdd e j)) * lineEvalRingHom io t (pderiv (R := ℂ_[p]) (Fin.castAdd e j) F) := by
  rw [derivative_lineEvalRingHom, Fin.sum_univ_add]
  simp only [hu, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem ev_Eul (F : padicComplexPowerSeries p (d + 1 + e)) :
    lineEvalRingHom io t (partialEulerOperator₂ F) = PowerSeries.X * PowerSeries.derivative (R := CC) (lineEvalRingHom io t F) := by
  rw [ev_der' io hu, partialEulerOperator₂, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, lineEvalRingHom_X]; ring

theorem lineEvalRingHom_eq_C_constantCoeff {B : padicComplexPowerSeries p (d + 1 + e)}
    (hB : ∀ I : Fin (d + 1 + e) →₀ ℕ, (∃ j : Fin (d + 1), I (Fin.castAdd e j) ≠ 0) → coeff I B = 0) :
    lineEvalRingHom io t B = PowerSeries.C (io (constantCoeff B)) := by
  refine PowerSeries.derivative.ext ?_ (by rw [ev_cc, PowerSeries.constantCoeff_C])
  rw [ev_der' io hu, PowerSeries.derivative_C]
  exact Finset.sum_eq_zero fun j _ => by rw [pderiv_B hB, map_zero, mul_zero]
end Del

theorem tau_beta (hHT : openActionHodgeTateData p d e act c up) {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)
    (k : Fin (d + 1 + e)) : coordinatePointOfBeta c up io (beta p io θ c) k =
      ∑ j, θ j * io ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) k (Fin.castAdd e j)) := by
  have h1 : ∀ i : Fin (d + 1 + e), toV p (Pi.single i 1) = Pi.single i 1 := fun i => by
    funext m
    by_cases h : m = i <;> simp [toV, h]
  rw [coordinatePointOfBeta, ← linearFormMatrixInv_mul_linearFormMatrix hHT, Finset.sum_congr rfl fun i _ => by rw [beta, h1 i, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [linearFormMatrix_left, map_mul, mul_left_comm]

theorem beta_ne_zero_of_hodgeTate (hHT : openActionHodgeTateData p d e act c up) (G : GaussField₂ p (d + 1)) {x : Fin (d + 1 + e) → ℤ_[p]} (hx : x ≠ 0) :
    beta p G.io G.θ c x ≠ 0 := by
  classical
  intro h0
  let a : Fin (d + 1) → G.C' := fun j => ⟨G.io (c j (toV p x)), (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩⟩
  let P : MvPolynomial (Fin (d + 1)) G.C' := ∑ j, MvPolynomial.monomial (Finsupp.single j 1) (a j)
  have h1 : MvPolynomial.eval₂ G.C'.subtype G.θ P = 0 := by
    rw [← h0, beta, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (h := fun n e => G.θ n ^ e) (pow_zero _), pow_one, mul_comm]
    rfl
  have h2 := G.gauss P
  rw [h1, norm_zero, AbsoluteGrothendieck.GaussFields.HyodoTheorem.mvPolynomialGaussNorm, eq_comm, NNReal.coe_eq_zero] at h2
  have h3 : ∀ j, P.coeff (Finsupp.single j 1) = a j := fun j => by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun h => hb (Finsupp.single_left_injective one_ne_zero h)]
    · simp
  have h4 : ∀ j, c j (toV p x) = 0 := fun j => by
    have h5 : a j = 0 := by
      by_contra h6
      have h7 := Finset.le_sup (f := fun m => ‖((P.coeff m : G.C') : G.CC)‖₊)
        (CompatibilityTheory.MvPolynomial.mem_support_iff.2 (by rw [h3 j]; exact h6))
      rw [h2, h3 j, nonpos_iff_eq_zero, nnnorm_eq_zero] at h7
      exact h6 (Subtype.ext h7)
    exact (map_eq_zero G.io).1 (congrArg Subtype.val h5)
  exact hx (funext fun i => Subtype.ext (congrFun (hHT.2.2.2.2.1 _ h4) i))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
