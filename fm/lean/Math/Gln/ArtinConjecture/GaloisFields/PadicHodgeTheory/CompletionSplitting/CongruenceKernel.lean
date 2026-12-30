import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.ActionCongruence
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]
  {z : Fl p} {n : ℕ} {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p}

theorem Cong_weak {m : ℕ} (hm : m ≤ n) {a b : ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z n a b) : ArtinGalois.FrobeniusAnnulusCircle.Cong z m a b :=
  fun j => (pow_dvd_pow _ hm).trans (h1 j)

theorem Cong_trans {m : ℕ} {a b c : ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z m a b) (h2 : ArtinGalois.FrobeniusAnnulusCircle.Cong z m b c) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z m a c := fun j => by
  have e : (a - c) j = (a - b) j + (b - c) j := by simp only [Finsupp.sub_apply]; ring
  rw [e]; exact dvd_add (h1 j) (h2 j)

theorem Cong_symm {m : ℕ} {a b : ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z m a b) : ArtinGalois.FrobeniusAnnulusCircle.Cong z m b a := fun j => by
  have e : (b - a) j = -((a - b) j) := by simp only [Finsupp.sub_apply]; ring
  rw [e]; exact (h1 j).neg_right

theorem Cong_zero_iff {m : ℕ} (a : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : ArtinGalois.FrobeniusAnnulusCircle.Cong z m a 0 ↔ a ∈ UniformiserPowSubgroup z m := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.Cong; simp only [sub_zero]; rfl

theorem circleMap_X_pow_mul (h : IsEquivariantCircleMap z Φ) (k : ℕ) (a : Q p) : Φ (X p ^ k * a) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k (Φ a) := by
  induction k with
  | zero => rw [pow_zero, one_mul, mulX_zero]
  | succ k ih => rw [pow_succ', mul_assoc, h.mulX, ih, mulX_mulX, add_comm]

theorem tmul_alg (b : R) (s : Polynomial ℤ_[p]) (a : Q p) :
    b ⊗ₜ[Polynomial ℤ_[p]] (algebraMap (Polynomial ℤ_[p]) (Q p) s * a) = (algebraMap (Polynomial ℤ_[p]) R s * b) ⊗ₜ a := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]

theorem iR_mul_tmul_eq_mul_tmul (c b : R) (a : Q p) : iR p R c * (b ⊗ₜ a) = (c * b) ⊗ₜ a := by
  rw [baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem tensor_piece (h : IsEquivariantCircleMap z Φ) {m : ℕ} (hm : m ≤ n) (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (b : R) (a : Q p)
    (ha : Φ a ∈ UniformiserPowSubgroup z m) : ∃ (r : R) (W : AnnulusTensor p R), b ⊗ₜ a = iR p R r + iR p R (PolynomialVariableImage p R ^ m) * W := by
  obtain ⟨x', hx'⟩ := exists_mulX_eq_of_mem z m _ ha
  obtain ⟨a'', rfl⟩ := h.surj x'
  have h0 : Φ (a - X p ^ m * a'') = 0 := by rw [map_sub, circleMap_X_pow_mul h, hx', sub_self]
  obtain ⟨a0, s, hs⟩ := (h.ker _).1 h0
  obtain ⟨u, hu⟩ := hn
  have ea : a = algebraMap (Polynomial ℤ_[p]) (Q p) (Polynomial.X ^ m) * a'' + algebraMap (Polynomial ℤ_[p]) (Q p) (p : Polynomial ℤ_[p]) * a0 +
      algebraMap (Polynomial ℤ_[p]) (Q p) s * 1 := by
    rw [map_pow, algebraMap_annulus_X, map_natCast, mul_one]; linear_combination hs
  refine ⟨algebraMap (Polynomial ℤ_[p]) R s * b, b ⊗ₜ a'' + (PolynomialVariableImage p R ^ (n - m) * u * b) ⊗ₜ a0, ?_⟩
  have e1 : algebraMap (Polynomial ℤ_[p]) R (Polynomial.X ^ m) * b = PolynomialVariableImage p R ^ m * b := by rw [map_pow]; rfl
  have e2 : algebraMap (Polynomial ℤ_[p]) R (p : Polynomial ℤ_[p]) * b = PolynomialVariableImage p R ^ m * (PolynomialVariableImage p R ^ (n - m) * u * b) := by
    rw [map_natCast, hu, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  rw [ea, TensorProduct.tmul_add, TensorProduct.tmul_add, tmul_alg, tmul_alg, tmul_alg, mul_add', iR_mul_tmul_eq_mul_tmul,
    iR_mul_tmul_eq_mul_tmul, baseChangeInclusion_apply_eq_tmul_one, e1, e2]
  abel

theorem sum_piece (h : IsEquivariantCircleMap z Φ) {m : ℕ} (hm : m ≤ n) (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (q : Idx p R →₀ Q p)
    (hq : ∀ i, Φ (q i) ∈ UniformiserPowSubgroup z m) : ∃ (r : R) (W : AnnulusTensor p R), Tm q = iR p R r + iR p R (PolynomialVariableImage p R ^ m) * W := by
  rw [Tm, Finsupp.liftAddHom_apply]
  unfold Finsupp.sum
  refine Finset.sum_induction _ (fun t => ∃ (r : R) (W : AnnulusTensor p R), t = iR p R r + iR p R (PolynomialVariableImage p R ^ m) * W)
    ?_ ?_ ?_
  · rintro a b ⟨r1, W1, h1⟩ ⟨r2, W2, h2⟩
    exact ⟨r1 + r2, W1 + W2, by rw [h1, h2, map_add, mul_add']; abel⟩
  · exact ⟨0, 0, by rw [map_zero, mul_zero', add_zero]⟩
  · intro i _
    exact tensor_piece h hm hn (bb p R i) (q i) (hq i)

variable (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R)) (h : IsEquivariantCircleMap z Φ)

theorem cl_ker_mpr {m : ℕ} (hm : m ≤ n) (y : AnnulusBaseChange p R) (r : R) (hy : y - ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ m)
    (i : Idx p R) : ArtinGalois.FrobeniusAnnulusCircle.Cong z m (LiftedCircleCoordinates hn hnt hX h y i) 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
  obtain ⟨c, hc⟩ := hy
  have ey : y = ιQ p R r + AnnulusBaseChangeX p R ^ m * c := by linear_combination -hc
  have e : Lam hn hnt hX h (tl n y) = Finsupp.mapRange (mulXQuotient z n m) (map_zero _) (Lam hn hnt hX h (tl n c)) := by
    rw [normalForm_truncationLift_of_eval_eq hn hnt hX h y (iR p R r + iR p R (PolynomialVariableImage p R ^ m) * tl n c), map_add, normalForm_base_eq_zero, zero_add, normalForm_X_pow_mul]
    rw [ey, ev_add, ev_mul, ev_pow, ev_ιQ, ev_annulusBaseChangeX, ← mk_truncationLift_eq_eval, map_add, map_mul, map_pow, map_pow]
    rfl
  have h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h y i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z m (LiftedCircleCoordinates hn hnt hX h c i)) := by
    rw [← circleQuotientMk_eq_iff_cong, circleQuotientMk_liftedCircleCoordinates, e, Finsupp.mapRange_apply, ← circleQuotientMk_liftedCircleCoordinates, mulXQuotient_mk]
  exact Cong_trans (Cong_weak hm h1) ((Cong_zero_iff _).2 (mulX_mem_uniformiserPowSubgroup z m _))

theorem cl_ker_mp {m : ℕ} (hm : m ≤ n) (hn0 : 0 < n) (y : AnnulusBaseChange p R) (hy : ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z m (LiftedCircleCoordinates hn hnt hX h y i) 0) :
    ∃ r : R, y - ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ m := by
  obtain ⟨q, w, hqw⟩ := exists_normal_form_mod_pow hX n (tl n y)
  have hL : Lam hn hnt hX h (tl n y) = Finsupp.mapRange (fun a => mkC z n (Φ a)) (by rw [map_zero, map_zero]) q := by
    rw [hqw, map_add, normalForm_sum_eq_mapRange hn hnt hX h hn0, Lam_Xn, add_zero]
  have hq : ∀ i, Φ (q i) ∈ UniformiserPowSubgroup z m := by
    intro i
    have h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h y i) (Φ (q i)) := by
      rw [← circleQuotientMk_eq_iff_cong, circleQuotientMk_liftedCircleCoordinates, hL, Finsupp.mapRange_apply]
    exact (Cong_zero_iff _).1 (Cong_trans (Cong_symm (Cong_weak hm h1)) (hy i))
  obtain ⟨r, W, hrW⟩ := sum_piece h hm hn q hq
  refine ⟨r, ?_⟩
  have hpow : iR p R (PolynomialVariableImage p R ^ n) = iR p R (PolynomialVariableImage p R ^ m) * iR p R (PolynomialVariableImage p R ^ (n - m)) := by
    rw [← map_mul, ← pow_add, Nat.add_sub_cancel' hm]
  have key : adicCompletionEval n (y - ιQ p R r - AnnulusBaseChangeX p R ^ m *
      AdicCompletion.of _ _ (W + iR p R (PolynomialVariableImage p R ^ (n - m)) * w)) = 0 := by
    rw [ev_sub, ev_sub, ev_mul, ev_pow, ev_annulusBaseChangeX, ev_ιQ, ev_of, ← mk_truncationLift_eq_eval, hqw, hrW, ← map_pow, ← map_mul, ← map_sub,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    convert Ideal.zero_mem (Ideal.span {AnnulusTensorVariable p R} ^ n) using 1
    rw [hpow, AnnulusTensorVariable, ← map_pow]; ring
  have hmem := Ideal.add_mem _ (Ideal.pow_le_pow_right hm (ker_ev n _ key))
    (Ideal.mul_mem_right (AdicCompletion.of _ _ (W + iR p R (PolynomialVariableImage p R ^ (n - m)) * w)) _
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (AnnulusBaseChangeX p R)) m))
  convert hmem using 1; ring

end
end ArtinGaloisProofs.CircleQuotientSplitting
