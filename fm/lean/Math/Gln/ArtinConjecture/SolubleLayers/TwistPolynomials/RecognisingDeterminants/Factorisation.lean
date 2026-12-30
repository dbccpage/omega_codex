import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants.MultiAffinePolynomials
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.G.PrincipalMinorRecognition
open MvPolynomial
variable {ι R R' K Ω : Type} [CommRing R] [CommRing R'] [Field K] [Field Ω] {Z : Finset ι}

theorem deg_map_le (f : R →+* R') (P : MvPolynomial ι R) (i) : degreeOf i (map f P) ≤ degreeOf i P := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]; exact Finset.sup_mono (support_map_subset _ _)

theorem deg_map_eq (f : R →+* R') (hf : Function.Injective f) (P : MvPolynomial ι R) (i) :
    degreeOf i (map f P) = degreeOf i P := by rw [degreeOf_eq_sup, degreeOf_eq_sup, support_map_of_injective _ hf]

theorem exists_primitive (V : ValuationSubring K) (f : V →+* Ω) {P : MvPolynomial ι K} (h : P ≠ 0) :
    ∃ c P₀, P = C c * map (algebraMap V K) P₀ ∧ map f P₀ ≠ 0 ∧ ∀ y, degreeOf y (map f P₀) ≤ degreeOf y P := by
  obtain ⟨m, hm, le⟩ := P.support.exists_max_image (fun m => V.valuation (coeff m P)) (support_nonempty.2 h)
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff] at hm
  obtain ⟨P₀, e⟩ : C (coeff m P)⁻¹ * P ∈ Set.range (map (algebraMap V K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.1 hx
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).1 (le n (by simpa [hm] using hn))
    exact ⟨a, by rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, ← ha]; field_simp; rfl⟩
  have inj := IsFractionRing.injective V K
  have one : coeff m P₀ = 1 := inj (by rw [← CompatibilityTheory.MvPolynomial.coeff_map, e]; simp [hm])
  refine ⟨coeff m P, P₀, by rw [e, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hm, C_1, one_mul],
    CompatibilityTheory.MvPolynomial.ne_zero_iff.2 ⟨m, by simp [CompatibilityTheory.MvPolynomial.coeff_map, one]⟩, fun y => (deg_map_le _ _ _).trans ?_⟩
  rw [← deg_map_eq _ inj, e]; exact degreeOf_C_mul_le _ _ _

def EvenOff (Z : Finset ι) (F : MvPolynomial ι K) : Prop := ∀ P, P ∣ F → ∃ k, ∀ y ∉ Z, degreeOf y P = k

theorem evenOff_of_place (V : ValuationSubring K) (f : V →+* Ω) {F : MvPolynomial ι V} {B : MvPolynomial ι Ω}
    (hB : Prime B) (h1 : ∀ y ∉ Z, degreeOf y B = 1) {n : ℕ} (hn : ∀ y, degreeOf y (map (algebraMap V K) F) ≤ n) {c : Ω}
    (hc : c ≠ 0) (h : map f F = C c * B ^ n) : EvenOff Z (map (algebraMap V K) F) := by
  rintro P ⟨Q, e⟩
  have inj := map_injective (σ := ι) _ (IsFractionRing.injective V K)
  have F0 : map f F ≠ 0 := by simp [h, hc, hB.ne_zero]
  obtain ⟨P0, Q0⟩ : P ≠ 0 ∧ Q ≠ 0 := mul_ne_zero_iff.1 (e ▸ (map_ne_zero_iff _ inj).2 (ne_zero_of_map F0))
  obtain ⟨a, P₀, eP, p0, dP⟩ := exists_primitive V f P0
  obtain ⟨b, Q₀, eQ, q0, dQ⟩ := exists_primitive V f Q0
  obtain ⟨m, hm⟩ := ne_zero_iff.1 (mul_ne_zero p0 q0)
  rw [← map_mul, coeff_map] at hm
  have e1 : map (algebraMap V K) F = C (a * b) * map (algebraMap V K) (P₀ * Q₀) := by
    rw [e, eP, eQ, map_mul, map_mul]; ring
  have e2 : C (coeff m (P₀ * Q₀)) * F = C (coeff m F) * (P₀ * Q₀) := inj (by
    rw [map_mul, map_mul, map_C, map_C, ← coeff_map (algebraMap V K), ← coeff_map (algebraMap V K),
      e1, coeff_C_mul, C_mul (a := a * b)]; ring)
  replace e2 := congrArg (map f) e2
  simp only [map_mul, map_C, h] at e2
  rw [← mul_assoc, ← C_mul] at e2
  have u := (mul_ne_zero hm hc).isUnit.map (C (σ := ι))
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow (q := map f P₀) hB n).1 (u.dvd_mul_left.1 (by rw [e2]; exact (dvd_mul_right _ _).mul_left _))
  refine ⟨k, fun y hy => ?_⟩
  have pw (k : ℕ) : degreeOf y (B ^ k) = k := by rw [degreeOf_pow_eq _ _ _ hB.ne_zero, h1 y hy, mul_one]
  have a1 := deg_of_dvd hk.dvd (pow_ne_zero _ hB.ne_zero) y
  have a2 := deg_of_dvd hk.symm.dvd p0 y
  have a3 := (congrArg (degreeOf y) e2).trans_le (degreeOf_C_mul_le _ _ _)
  have a4 := hn y
  rw [degreeOf_mul_eq u.ne_zero (pow_ne_zero _ hB.ne_zero), degreeOf_mul_eq p0 q0] at a3
  rw [e, degreeOf_mul_eq P0 Q0] at a4
  rw [pw] at a1 a2 a3
  have := dP y
  have := dQ y
  omega

theorem IsMultiAffine.exists_factor [CharZero K] {A : MvPolynomial ι K} (h : IsMultiAffine A) {i j k} (h0 : dis A i j k ≠ 0)
    (sq : IsSquare (dis A i j k)) : ∃ P Q, phi A i j = P * Q ∧ degreeOf k P ≤ 1 ∧ degreeOf k Q ≤ 1 := by
  by_cases h2 : pderiv k (pderiv k (phi A i j)) = 0
  · exact ⟨_, 1, (mul_one _).symm, deg_le_one h2, by simp⟩
  obtain ⟨S, e⟩ := sq
  have hS := pderiv_eq_zero_of_dvd ⟨S, e⟩ h0 (h.pderiv_discriminant_eq_zero (y := k) (by simp))
  have e1 : (pderiv k (phi A i j) - S) * (pderiv k (phi A i j) + S) = phi A i j * (2 * pderiv k (pderiv k (phi A i j))) := by
    rw [h.pderiv_pderiv_phi]; rw [dis] at e; linear_combination e
  have h3 : pderiv k (pderiv k (pderiv k (phi A i j))) = 0 := by
    rw [h.pderiv_pderiv_phi, two_mul]; simp [phi, res, pderiv_pderiv_comm₂ k i, pderiv_pderiv_comm₂ k j, h.dd]
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (e1.trans_ne (mul_ne_zero (ne_zero_of_map (ne_zero_of_map h2)) (mul_ne_zero two_ne_zero h2)))
  obtain ⟨P, Q, hP, hQ, e2⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro _ e1.symm)
  exact ⟨P, Q, e2, (deg_of_dvd hP a k).trans (deg_le_one (by simp [hS, h3])),
    (deg_of_dvd hQ b k).trans (deg_le_one (by simp [hS, h3]))⟩

variable [DecidableEq ι] {w : ι} {t : ι → K}

def line (w : ι) (t : ι → K) : MvPolynomial ι K →ₐ[K] Polynomial K := aeval fun i => if i = w then .X else .C (t i)

theorem line_X (i) : line w t (X i) = if i = w then .X else .C (t i) := aeval_X _ _

theorem eval_line (x : K) (F) : (line w t F).eval x = eval (Function.update t w x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp [a, b]
  | mul_X _ i a => by_cases h : i = w <;> simp [a, line_X, h]

theorem derivative_line (F) : (line w t F).derivative = line w t (pderiv w F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp [a, b]
  | mul_X _ i a => rw [pderiv_mul]; by_cases h : i = w <;> simp [a, line_X, h]

variable [CharZero K]

theorem IsMultiAffine.line_eq {F : MvPolynomial ι K} (h : IsMultiAffine F) (ht : t w = 0) :
    line w t F = .C (eval t F) + .X * .C (eval t (pderiv w F)) := by
  have e (F) : (line w t F).coeff 0 = eval t F := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_line, ← ht, Function.update_eq_self]
  have h1 := Polynomial.eq_C_of_derivative_eq_zero ((derivative_line (w := w) (t := t) (pderiv w F)).trans (by simp [h.dd]))
  rw [e] at h1
  rw [← sub_eq_iff_eq_add]
  exact (Polynomial.eq_C_of_derivative_eq_zero (by simp [derivative_line, h1])).trans (by simp [e])

theorem isSquare_of_lines [IsAlgClosed K] [Finite ι] {A D : MvPolynomial ι K} (hA : constantCoeff A ≠ 0)
    (hD : constantCoeff D ≠ 0) (hw : w ∉ Z) (hZ : ∀ y ∈ Z, pderiv y D = 0) (even : EvenOff Z D)
    (h : ∀ t : ι → K, t w = 0 → (∀ y ∈ Z, t y = 0) → eval t A ≠ 0 → IsSquare (line w t D)) : IsSquare D := by
  suffices ∀ R S, D = S ^ 2 * R → IsSquare D from this D 1 (by simp)
  intro R
  induction R using (wellFounded_dvdNotUnit (α := MvPolynomial ι K)).induction with | _ R ih
  intro S e
  have D0 := ne_zero_of_map hD
  have R0 : R ≠ 0 := right_ne_zero_of_mul (e ▸ D0)
  by_cases u : IsUnit R
  · obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 u
    exact e ▸ (IsSquare.sq S).mul (IsSquare.map C (IsAlgClosed.exists_eq_mul_self r))
  obtain ⟨q, hq, R, rfl⟩ := WfDvdMonoid.exists_irreducible_factor u R0
  by_cases d : q ∣ R
  · obtain ⟨R, rfl⟩ := d
    exact ih R ⟨right_ne_zero_of_mul (right_ne_zero_of_mul R0), q * q, by simp [hq.not_isUnit], by ring⟩ (S * q) (by rw [e]; ring)
  have qD : q ∣ D := e ▸ (dvd_mul_right _ _).mul_left _
  have qZ (y) (hy : y ∈ Z) := pderiv_eq_zero_of_dvd qD D0 (hZ y hy)
  have RZ (y) (hy : y ∈ Z) := pderiv_eq_zero_of_dvd (A := R) (e ▸ (dvd_mul_left _ _).mul_left _) D0 (hZ y hy)
  have qw : degreeOf w q ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_deg hq.ne_zero hq.not_isUnit
    obtain ⟨k, hk⟩ := even q qD
    rwa [hk w hw, ← hk y fun m => hy (deg_zero (qZ y m))]
  have d1 : ¬ q ∣ pderiv w q := fun d => (deg_of_dvd d (mt deg_zero qw) w).not_gt <|
    (degreeOf_lt_iff (Nat.pos_of_ne_zero qw)).2 fun m hm => not_le.1 fun l => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm (by
      rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, coeff_of_lt w (l.trans_lt (by simp)), zero_mul])
  obtain ⟨κ, hκ⟩ : ∃ κ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K, ∀ i, κ (X i) = if i = w ∨ i ∈ Z then 0 else X i :=
    ⟨aeval _, aeval_X _⟩
  have κw (F) : pderiv w (κ F) = 0 := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => simp [a, b]
    | mul_X _ i a => by_cases h : i = w <;> by_cases h' : i ∈ Z <;> simp [a, hκ, h, h']
  have κe (x F) : eval x (κ F) = eval (fun i => if i = w ∨ i ∈ Z then 0 else x i) F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => simp [a, b]
    | mul_X _ i a => by_cases h : i = w ∨ i ∈ Z <;> simp [a, hκ, h]
  have d2 : ¬ q ∣ κ (A * D) := fun d => qw (deg_zero (pderiv_eq_zero_of_dvd d (ne_zero_of_map (f := eval 0) (by
    rw [κe]; simp [hA, hD])) (κw _)))
  have := (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime
  refine (hq.prime.not_dvd_mul (hq.prime.not_dvd_mul d1 d) d2 ?_).elim
  rw [← Ideal.mem_span_singleton, ← IsPrime.vanishingIdeal_zeroLocus (K := K) (Ideal.span {q})]
  intro x hx
  replace hx : eval x q = 0 := hx q (Ideal.mem_span_singleton_self q)
  change eval x _ = 0
  rw [map_mul, κe, mul_eq_zero, or_iff_not_imp_right, map_mul, mul_eq_zero, not_or]
  set t := fun i => if i = w ∨ i ∈ Z then 0 else x i
  rintro ⟨tA, tD⟩
  obtain ⟨T, hT⟩ := h t (by simp [t]) (fun y hy => by simp [t, hy]) tA
  have S0 : line w t S ≠ 0 := fun z => tD (by simpa [e, z] using (eval_line (w := w) (t := t) (t w) D).symm)
  rw [e, map_mul, map_pow, map_mul, ← sq] at hT
  obtain ⟨U, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ hT)
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ S0)] at hT
  have val {F} (hF : ∀ y ∈ Z, pderiv y F = 0) : (line w t F).eval (x w) = eval x F :=
    (eval_line _ F).trans (hom_congr_vars (by ext; simp) (fun i hi _ => by
      have n : i ∉ Z := fun m => mem_vars_iff_degreeOf_ne_zero.1 hi (deg_zero (hF i m))
      by_cases h : i = w <;> simp [t, h, n]) rfl)
  have U0 : U.eval (x w) = 0 := by simpa [val qZ, hx] using congrArg (Polynomial.eval (x w)) hT.symm
  simpa [sq, U0, derivative_line, val qZ, val RZ, hx, val (F := pderiv w q) fun y hy => by rw [pderiv_pderiv_comm₂, qZ y hy, map_zero]]
    using congrArg (fun P : Polynomial K => P.derivative.eval (x w)) hT

end ArtinSoluble.G.PrincipalMinorRecognition
