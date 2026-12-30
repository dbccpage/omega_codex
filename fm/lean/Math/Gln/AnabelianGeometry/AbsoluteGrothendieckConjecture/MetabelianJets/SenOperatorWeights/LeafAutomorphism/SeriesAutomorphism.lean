import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 MvPowerSeries AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
set_option autoImplicit false
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem seriesTwist_seriesTwist_eq_self (γ γ' : CC →+* CC) (u u' : Fin (m + 1) → CC) (h1 : ∀ x, γ' (γ x) = x)
    (h2 : ∀ i, u' i * γ' (u i) = 1) (f : PS m CC) : tw γ' u' (tw γ u f) = f := by
  ext I
  rw [coeff_seriesTwist, coeff_seriesTwist, map_mul, map_prod, h1, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => by rw [map_pow, ← mul_pow, h2, one_pow], one_mul]

def seriesTwistEquiv (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (hu : ∀ i, u i ≠ 0) : PS m CC ≃+* PS m CC where
  toFun := tw (γ : CC →+* CC) u
  invFun := tw (γ.symm : CC →+* CC) fun i => γ.symm (u i)⁻¹
  left_inv := seriesTwist_seriesTwist_eq_self _ _ _ _ (fun x => γ.symm_apply_apply x) fun i => by
    change γ.symm (u i)⁻¹ * γ.symm (u i) = 1
    rw [← map_mul, inv_mul_cancel₀ (hu i), map_one]
  right_inv := seriesTwist_seriesTwist_eq_self _ _ _ _ (fun x => γ.apply_symm_apply x) fun i => by
    change u i * γ (γ.symm (u i)⁻¹) = 1
    rw [γ.apply_symm_apply, mul_inv_cancel₀ (hu i)]
  map_mul' := seriesTwist_mul _ u
  map_add' := seriesTwist_add _ u

def fractionTwistEquiv (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (hu : ∀ i, u i ≠ 0) : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC :=
  IsFractionRing.ringEquivOfRingEquiv (seriesTwistEquiv γ u hu)

theorem fractionTwistEquiv_algebraMap (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (hu : ∀ i, u i ≠ 0) (g : PS m CC) :
    fractionTwistEquiv γ u hu (ik g) = ik (tw (γ : CC →+* CC) u g) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (seriesTwistEquiv γ u hu) g

theorem eulerOperator_fractionTwistEquiv_comm (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (hu : ∀ i, u i ≠ 0) (w : Fin (m + 1) → ℤ)
    (x : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (fractionTwistEquiv γ u hu x) = fractionTwistEquiv γ u hu (EulerDerivationFractionField w x) := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  have hs' : tw (γ : CC →+* CC) u s ≠ 0 := fun h0 =>
    hs ((seriesTwistEquiv γ u hu).injective (h0.trans (map_zero (seriesTwistEquiv γ u hu)).symm))
  have hx' : fractionTwistEquiv γ u hu x * ik (tw (γ : CC →+* CC) u s) = ik (tw (γ : CC →+* CC) u a) := by
    rw [← fractionTwistEquiv_algebraMap γ u hu, ← fractionTwistEquiv_algebraMap γ u hu, ← map_mul, hx]
  rw [fractionEuler_eq_quotient_rule w _ _ _ hs' hx', fractionEuler_eq_quotient_rule w _ _ _ hs hx, map_div₀, map_sub, map_mul, map_mul, map_pow]
  simp only [fractionTwistEquiv_algebraMap, twist_seriesEuler_comm]

theorem exists_eq_smul_of_cross_mul_eq {K : Type} [Field K] {R : ℕ} (d x : Fin R → K) (hd : d ≠ 0) (hx : ∀ i j, x j * d i = x i * d j) :
    ∃ c : K, x = c • d := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
  have hi' : d i ≠ 0 := hi
  refine ⟨x i / d i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi', hx]

theorem key_theta_defect_under_twist {K : Type} [Field K] {R : ℕ} (E : K → K)
    (hsum : ∀ f : Fin R → K, E (∑ j, f j) = ∑ j, E (f j)) (h0 : E 0 = 0) (h1 : E 1 = 0)
    (hmul : ∀ x y, E (x * y) = E x * y + x * E y) (g : K →+* K) (hg : ∀ x, E (g x) = g (E x))
    (J J' T : Matrix (Fin R) (Fin R) K) (hJ : J * J' = 1) (A : K) (x : Fin R → K) :
    (fun r => E (Matrix.vecMul (g ∘ x) J' r) - Matrix.vecMul (Matrix.vecMul (g ∘ x) J') T r) -
      Matrix.vecMul (g ∘ fun r => E (x r) - Matrix.vecMul x T r) J' - A • Matrix.vecMul (g ∘ x) J' =
    -Matrix.vecMul (Matrix.vecMul (Matrix.vecMul (g ∘ x) J') (J.map E + T * J - J * T.map g + A • J)) J' := by
  have hJ' : J' * J = 1 := mul_eq_one_comm.1 hJ
  have hE : J.map E * J' + J * J'.map E = 0 := by
    ext i j
    have e : E ((J * J') i j) = 0 := by
      rw [hJ, Matrix.one_apply]; split_ifs <;> assumption
    rw [Matrix.mul_apply, hsum] at e
    simpa only [hmul, Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.zero_apply] using e
  have hE' : J' * J.map E * J' = -J'.map E := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hE, Matrix.mul_neg, ← Matrix.mul_assoc, hJ', Matrix.one_mul]
  have e1 : (fun r => E (Matrix.vecMul (g ∘ x) J' r) - Matrix.vecMul (Matrix.vecMul (g ∘ x) J') T r) =
      Matrix.vecMul (fun r => g (E (x r))) J' + Matrix.vecMul (g ∘ x) (J'.map E) -
        Matrix.vecMul (g ∘ x) (J' * T) := by
    funext r
    rw [Matrix.vecMul_vecMul]
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.vecMul, dotProduct, hsum, hmul, Function.comp, hg,
      Finset.sum_add_distrib, Matrix.map_apply]
  have e2 : (g ∘ fun r => E (x r) - Matrix.vecMul x T r) =
      (fun r => g (E (x r))) - Matrix.vecMul (g ∘ x) (T.map g) := by
    funext r
    simp only [Function.comp, map_sub, Pi.sub_apply, RingHom.map_vecMul]
  have e3 : J' * (J.map E + T * J - J * T.map g + A • J) * J' = -J'.map E + J' * T - T.map g * J' + A • J' := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul, hE',
      ← Matrix.mul_assoc J' J, hJ', Matrix.one_mul, Matrix.mul_smul, hJ', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc J' (T * J), Matrix.mul_assoc T, hJ, Matrix.mul_one]
  rw [e1, e2, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc, e3, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_neg,
    Matrix.vecMul_smul]
  abel

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
