import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.M Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem v1_m {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : ℕ) (γ : A) : (vf p γ).map φ = vf p (φ γ) := by simp [vf]
theorem v1_c {A : Type} [CommRing A] {m i j : ℕ} (l : j ≤ i) (u : i ≤ 2 * m) : (vf (2 * m + 1) (0 : A) ^ m).coeff (j * (2 * m + 1) + 2 * m - i) = if j = i then (-1 : A) ^ i * (2 * m).choose i else 0 := by
  have e : vf (2 * m + 1) (0 : A) ^ m = ∑ b ∈ range (m + 1), ∑ a ∈ range (2 * (m - b) + 1), monomial ((2 * (2 * m + 1) + 1) * b + ((2 * m + 1) * a + (2 * (m - b) - a))) ((-1) ^ a * (2 * (m - b)).choose a * m.choose b : A) := by
    rw [vf, map_zero, add_zero, add_comm, add_pow, sub_eq_neg_add]
    refine sum_congr rfl fun b _ => ?_
    rw [← pow_mul _ 2, add_pow, mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one, map_natCast, pow_add _ (_ * b), pow_add _ (_ * a), pow_mul _ _ b, pow_mul _ _ a, neg_pow (X ^ _ : A[X])]; ring
  have k : ∀ b ∈ range (m + 1), ∀ a ∈ range (2 * (m - b) + 1), (2 * (2 * m + 1) + 1) * b + ((2 * m + 1) * a + (2 * (m - b) - a)) = j * (2 * m + 1) + 2 * m - i → b = 0 ∧ a = i ∧ j = i := fun b h a h' o => by
    rw [mem_range] at h h'
    have : (2 * m + 1) * j + (a + b) = (2 * m + 1) * (a + 2 * b) + i := by zify [show a ≤ 2 * (m - b) by omega, show b ≤ m by omega, show i ≤ j * (2 * m + 1) + 2 * m by omega] at o ⊢; linear_combination -o
    have c := congrArg (· % (2 * m + 1)) this
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a + b < 2 * m + 1 by omega), Nat.mod_eq_of_lt (show i < 2 * m + 1 by omega)] at c
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_right_cancel (c ▸ this))
    omega
  simp only [e, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single_of_mem 0 (by simp) fun b h n => sum_eq_zero fun a h' => if_neg fun o => n (k b h a h' o).1, sum_eq_single_of_mem i (by simp; omega) fun a h n => if_neg fun o => n (k 0 (by simp) a h o).2.1]
  exact if_congr ⟨fun o => (k 0 (by simp) i (by simp; omega) o).2.2, by rintro rfl; rw [mul_zero, zero_add, mul_comm _ j, Nat.sub_zero, Nat.add_sub_assoc u]⟩ (by simp) rfl
def auxiliarySquareMatrix {A : Type} [CommRing A] (p m : ℕ) (γ : A) : Matrix (Fin p) (Fin p) A := fun j i => (vf p γ ^ m).coeff (j * p + 2 * m - i)
theorem v1_a {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p m : ℕ) (γ : A) : φ (auxiliarySquareMatrix p m γ).det = (auxiliarySquareMatrix p m (φ γ)).det :=
  (φ.map_det _).trans (congrArg _ (Matrix.ext fun j i => by simp only [auxiliarySquareMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, ← v1_m, ← Polynomial.map_pow, coeff_map]))
theorem v1_k {k : Type} [Field k] {p m : ℕ} [hp : Fact p.Prime] [CharP k p] (p2 : p ≠ 2) (hm : p = 2 * m + 1) {c : k} (h : (auxiliarySquareMatrix p m c).det ≠ 0) {P Q γ : k[X]} (g : γ ≠ 0) (d : P.natDegree < p)
    (e : 2 * P * γ ^ p = 2 * derivative Q * vf p c + Q * derivative (vf p c)) : P = 0 := by
  obtain ⟨f, hf⟩ : ∃ f, vf p c = f := ⟨_, rfl⟩
  rw [hf] at e
  have c0 : ((p : ℕ) : k[X]) = 0 := CharP.cast_eq_zero _ _
  have two : (2 : k[X]) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff k[X] p 2).1 o))
  have e1 : derivative (Q * f ^ (m + 1)) = γ ^ p * (P * f ^ m) := mul_left_cancel₀ two (by
    have c1 := c0
    rw [hm] at c1
    push_cast at c1
    rw [derivative_mul, derivative_pow_succ, map_add, map_natCast, map_one]
    linear_combination -f ^ m * e + Q * f ^ m * derivative f * c1)
  have e2 : ∀ (i : ℕ) (R : k[X]), derivative^[i] (γ ^ p * R) = γ ^ p * derivative^[i] R := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro R; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_mul, derivative_pow, map_natCast, c0, ← ih]; simp
  have e3 : derivative^[2 * m] (P * f ^ m) = 0 := (mul_eq_zero.1 (by
    rw [← e2, ← e1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm, iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff k[X] p _).2 (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul])).resolve_left (pow_ne_zero p g)
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i => P.coeff i) (funext fun j => by
    have := congrArg (coeff · (j * p)) e3
    simp only [coeff_iterate_derivative, coeff_zero, nsmul_eq_mul, mul_eq_zero, Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_eq_zero_iff, mem_range, CharP.cast_eq_zero_iff k p] at this
    refine Eq.trans ?_ (this.resolve_left fun ⟨i, l, o⟩ => Nat.not_dvd_of_pos_of_lt (n := 2 * m - i) (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_left p j)).1 (Nat.add_sub_assoc l.le _ ▸ o)))
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow' d, sum_range, sum_mul, finsetSum_coeff]
    show ∑ i, auxiliarySquareMatrix p m c j i * P.coeff i = _
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by have := i.2; omega), mul_comm, ← hf]; rfl)
  exact Polynomial.ext fun i => (lt_or_ge i p).elim (fun l => congrFun this ⟨i, l⟩) fun l => coeff_eq_zero_of_natDegree_lt (d.trans_le l)
theorem v1_holds : V1 := by
  intro p hp p2
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two p2
  have mo : (X ^ (2 * p) + 2 * (X - X ^ p) : ℤ[X]).Monic := monic_X_pow_add ((show (2 * (X - X ^ p) : ℤ[X]).degree ≤ p by have := hp.1.pos; compute_degree!).trans_lt (Nat.cast_lt.2 (lt_two_mul_self hp.1.pos)))
  have := mo.finite_adjoinRoot
  obtain ⟨R, R1, R2⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) (AdjoinRoot.mkₐ (X ^ (2 * p) + 2 * (X - X ^ p) : ℤ[X]) (-vf p 0))
  obtain ⟨u, hu⟩ := AdjoinRoot.mk_eq_zero.1 ((aeval_algHom_apply (AdjoinRoot.mkₐ _) _ R).symm.trans R2)
  obtain ⟨k, κ, _, _, _, _, _, _, _, _, _, Γ, S⟩ := cm_res (F := Qb p) (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) fun _ => rfl
  have z : ∀ c : unitBallValuationSubring₂ p, algebraMap _ k c = 0 ↔ ‖c.1‖ < 1 := fun c => (map_eq_zero (algebraMap k κ)).symm.trans (IsScalarTower.algebraMap_apply (unitBallValuationSubring₂ p) k κ c ▸ S.z (cm_c c))
  obtain ⟨c, hc⟩ : ∃ c : k, eval c (X * R.map (algebraMap ℤ k) * (auxiliarySquareMatrix p m X).det) ≠ 0 := not_forall.1 (mt (Polynomial.zero_of_eval_zero _) (mul_ne_zero (mul_ne_zero X_ne_zero (R1.map _).ne_zero) fun o => by
    have := v1_a (evalRingHom (0 : k)) p m X
    subst hm
    rw [o, map_zero, coe_evalRingHom, eval_X, Matrix.det_of_isLowerTriangular (auxiliarySquareMatrix (2 * m + 1) m (0 : k)) fun j i (l : j.1 < i.1) => (v1_c l.le (Nat.le_of_lt_succ i.2)).trans (if_neg l.ne), eq_comm, prod_eq_zero_iff] at this
    obtain ⟨i, -, o⟩ := this
    rw [auxiliarySquareMatrix, v1_c le_rfl (Nat.le_of_lt_succ i.2), if_pos rfl, mul_eq_zero, CharP.cast_eq_zero_iff k (2 * m + 1)] at o
    exact o.elim (by simp) fun o => (Nat.lt_succ_self _).not_ge (hp.1.dvd_factorial.1 (o.trans ⟨_, (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.2)).symm.trans (mul_assoc _ _ _)⟩))))
  obtain ⟨c, rfl⟩ := S.rs c
  obtain ⟨t, t1, -, t2, t3⟩ := C.exists_teichmuller_norm_sub_pow_lt_one c.2 0
  rw [pow_zero, pow_one] at t3
  rw [eval_mul, eval_mul, eval_X, eval_map_algebraMap, ← coe_evalRingHom, v1_a, coe_evalRingHom, eval_X, sub_eq_zero.1 ((map_sub (algebraMap _ k) c ⟨t, t2⟩).symm.trans ((z _).2 t3)), ← v1_a, aeval_algebraMap_apply, ← map_mul, ← map_mul] at hc
  refine ⟨⟨t, t2⟩, t1, ?_⟩
  rintro K _ φ _ s rfl
  have ke := (IsLocalRing.ker_eq_maximalIdeal φ s).trans (IsLocalRing.ker_eq_maximalIdeal _ S.rs).symm
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.1).2 (map_natCast φ p ▸ ke.ge (by simp [RingHom.mem_ker]))
  replace hc := mt (SetLike.ext_iff.1 ke _).1 hc
  rw [RingHom.mem_ker, map_mul, map_mul, v1_a, show φ (aeval _ R) = aeval (φ _) R from (aeval_algHom_apply φ.toIntAlgHom _ R).symm, mul_eq_zero, mul_eq_zero, not_or, not_or] at hc
  rw [v1_m]
  generalize φ _ = γ at hc
  refine ⟨?_, by simpa [vf, hp.1.ne_zero] using hc.1.1, fun P Q c => v1_k p2 hm hc.2⟩
  obtain ⟨w, hw⟩ := sub_dvd_eval_sub (C γ) (-vf p 0) (R.map (algebraMap ℤ K[X]))
  replace hu := congrArg (mapRingHom (Int.castRingHom K)).toIntAlgHom hu
  rw [← aeval_algHom_apply] at hu
  rw [eval_map_algebraMap, eval_map_algebraMap, show -vf p (0 : K) = (mapRingHom (Int.castRingHom K)).toIntAlgHom (-vf p 0) by simp [vf], hu, show aeval (C γ) R = C (aeval γ R) from aeval_algHom_apply (C : K →+* K[X]).toIntAlgHom γ R] at hw
  refine ⟨C (aeval γ R)⁻¹ * w, C (aeval γ R)⁻¹ * u.map (Int.castRingHom K), ?_⟩
  rw [← C_1, ← inv_mul_cancel₀ hc.1.2, C_mul, eq_add_of_sub_eq hw]
  simp [vf, derivative_sq, derivative_X_pow, map_ofNat]
  ring
end ProPGrothendieck.CurveTowers.V
