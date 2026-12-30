import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem vf_isMonicOfDegree_two_mul_add_one {A : Type} [CommRing A] [Nontrivial A] (γ : A) : (vf p γ).IsMonicOfDegree (2 * p + 1) := by
  rw [vf, add_right_comm]
  refine .add_left (Nat.lt_succ_of_le (natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le (natDegree_X_le.trans hp.out.one_le) (natDegree_X_pow_le _) |>.trans_eq (max_self _))) (by simp))) (isMonicOfDegree_X_pow _ _)
omit hp in
theorem map_hyperellipticFamilyPolynomial {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (γ : A) : (vf p γ).map φ = vf p (φ γ) := by simp [vf]
theorem separable_and_eval_zero_ne_zero_of_ordinaryHyperelliptic {g : ℕ} {f : (unitBallValuationSubring₂ p)[X]} (m : f.Monic) (h : IsOrdinaryHyperellipticPolynomial g f) : (f.map (unitBallValuationSubring₂ p).subtype).Separable ∧ (f.map (unitBallValuationSubring₂ p).subtype).eval 0 ≠ 0 := by
  obtain ⟨s, z, -⟩ := h _ _ _ IsLocalRing.residue_surjective rfl
  have k : ∀ (a : unitBallValuationSubring₂ p) (q : (unitBallValuationSubring₂ p)[X]), (q.map (unitBallValuationSubring₂ p).subtype).eval a.1 = 0 → (q.map (IsLocalRing.residue _)).eval (IsLocalRing.residue _ a) = 0 := fun a q o => by
    rw [eval_map_apply, show q.eval a = 0 from Subtype.ext ((eval_map_apply (unitBallValuationSubring₂ p).subtype a).symm.trans o), map_zero]
  refine ⟨(isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ (Qb p) _ _).2 fun a => by_contra fun o => ?_, fun o => z (by simpa using k 0 f o)⟩
  simp only [not_or, not_not, coe_aeval_eq_eval, derivative_map] at o
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (unitBallValuationSubring₂ p) a from ⟨f, m, (eval_map _ _).symm.trans o.1⟩)
  exact (s.eval₂_derivative_ne_zero (.id _) (k a f o.1)) (by rw [derivative_map]; exact k a _ o.2)
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x w : F} (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  (sm : IsSmoothWithCoordinate v D L x) (dx : D x = 1)
include p2 na vc sm dx
theorem val_eq_one_and_val_deriv_eq_one_of_Un {W s} (h : IsSpecialFibrePoint₂ p v W) (u : IsParameterAt L W s) : v s = 1 ∧ v (D s) = 1 := by
  have s1 := CurveTowers.W.val_parameter_eq_one_of_Pt_of_Un h vc u
  refine ⟨s1, ((((s0_holds p F v D L p2 na vc x sm).2 s u.1).2.1 s1.le).1 ⟨u.1, s1.le, fun b m => not_lt.1 fun l => ?_⟩).trans (by rw [dx, map_one])⟩
  have e := W.valuation.map_eq_of_sub_lt (y := b ^ p) (valuation_lt_valuation_of_abv_lt_one h ((v.map_sub _ _).trans_lt l) s1)
  rw [map_pow] at e
  exact (e.ge.trans (pow_le_pow_left₀ zero_le (u.2.2 b m ((pow_lt_one_iff_of_nonneg zero_le hp.out.ne_zero).1 (e.trans_lt u.2.1))) p)).not_gt
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (v.pos_iff.1 (s1 ▸ one_pos)))) u.2.1 hp.out.one_lt)
omit p2 in
theorem exists_logDeriv_sub_inv_lt_one {γ : unitBallValuationSubring₂ p} (m : w ∈ L) (e : w ^ 2 = aeval x (vf p γ.1)) : ∃ u ∈ L, v (D u / u - w⁻¹) < 1 := by
  obtain ⟨x1, g, -⟩ := gauss_part05_lemma1 na sm.1
  have mo : ∀ {q : (Qb p)[X]} {n}, q.IsMonicOfDegree n → 1 ≤ v (aeval x q) := fun {q n} o => by simpa [o.2.coeff_natDegree] using g q q.natDegree
  have xO : x ∈ abvValuationSubring v na := x1.le
  have cO : algebraMap _ F γ.1 ∈ abvValuationSubring v na := (vc _).trans_le γ.2
  have w2 := mo (vf_isMonicOfDegree_two_mul_add_one (p := p) γ.1)
  have u2 := mo (((isMonicOfDegree_X_pow _ (p * 4)).sub (q := C 4 * X ^ (p * 3)) ((natDegree_C_mul_X_pow_le _ _).trans_lt (by have := hp.out.pos; omega))).sub (q := C (4 * γ.1)) ((natDegree_C _).trans_lt (Nat.mul_pos hp.out.pos four_pos)))
  rw [← e] at w2
  have d := congrArg D e
  simp only [vf, map_add, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_ofNat, pow_mul, pow_succ x, mul_comm 2 p] at e d u2
  have dt : D (x ^ p) = p * x ^ (p - 1) := by simp [D.leibniz_pow, dx]
  have tO := pow_mem xO p
  have zO := pow_mem xO (p - 1)
  generalize x ^ (p - 1) = z at dt zO
  have tL := pow_mem sm.1.1 p
  generalize x ^ p = t at *
  simp only [sq, D.leibniz, map_sub, dt, dx, smul_eq_mul, D.map_algebraMap] at d
  have wO : w ∈ abvValuationSubring v na := (pow_le_one_iff_of_nonneg (v.nonneg w) two_ne_zero).1 ((map_pow v w 2).symm.trans_le (e ▸ add_mem (add_mem (pow_mem (sub_mem xO tO) 2) (mul_mem (pow_mem tO 2) xO)) cO : w ^ 2 ∈ abvValuationSubring v na))
  have w1 : 1 ≤ v w := (one_le_pow_iff_of_nonneg (v.nonneg w) two_ne_zero).1 (w2.trans_eq (map_pow v w 2))
  have o2 := ofNat_mem (abvValuationSubring v na) 2
  have u1 : 1 ≤ v (2 * (w + x - t) + t ^ 2) := u2.trans (by
    rw [show t ^ 4 - 4 * t ^ 3 - 4 * algebraMap _ F γ.1 = (2 * (w + x - t) + t ^ 2) * (2 * (x - t - w) + t ^ 2) by linear_combination 4 * e, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (add_mem (mul_mem o2 (sub_mem (sub_mem xO tO) wO)) (pow_mem tO 2) : _ ∈ abvValuationSubring v na))
  refine ⟨_, add_mem (mul_mem (ofNat_mem L 2) (sub_mem (add_mem m sm.1.1) tL)) (pow_mem tL 2), ?_⟩
  rw [inv_eq_one_div, div_sub_div _ _ (v.pos_iff.1 (one_pos.trans_le u1)) (v.pos_iff.1 (one_pos.trans_le w1)), map_div₀, map_mul, div_lt_one (by positivity),
    show D (2 * (w + x - t) + t ^ 2) * w - (2 * (w + x - t) + t ^ 2) * 1 = p * (2 * z * (t * x - (x - t) + (t - 1) * w)) by
      simp only [sq, two_mul (_ - t), D.leibniz, map_add, map_sub, dt, dx, smul_eq_mul]; linear_combination d, map_mul]
  exact (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (by rw [← map_natCast (algebraMap (Qb p) F), vc]; exact M.norm_prime_lt_one_algClosure)
    (mul_mem (mul_mem o2 zO) (add_mem (sub_mem (mul_mem tO xO) (sub_mem xO tO)) (mul_mem (sub_mem tO (one_mem _)) wO)) : _ ∈ abvValuationSubring v na)).trans_le (one_le_mul_of_one_le_of_one_le u1 w1)
end ProPGrothendieck.CurveTowers.V
