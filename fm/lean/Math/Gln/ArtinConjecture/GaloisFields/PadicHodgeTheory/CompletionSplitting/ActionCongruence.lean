import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.EvaluationKernel
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]
  {z : Fl p} {n : ℕ} {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p}
  (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R)) (h : IsEquivariantCircleMap z Φ)

instance ideal_isTwoSided (I : Ideal (AnnulusTensor p R)) : I.IsTwoSided :=
  ⟨fun b ha => by convert Ideal.mul_mem_left _ b ha using 1; ring⟩

theorem Lam_eq_of_mk {t1 t2 : AnnulusTensor p R}
    (ht : Ideal.Quotient.mk (Ideal.span {AnnulusTensorVariable p R} ^ n) t1 = Ideal.Quotient.mk _ t2) :
    Lam hn hnt hX h t1 = Lam hn hnt hX h t2 := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
  obtain ⟨c, hc⟩ := ht
  have e : t1 = t2 + iR p R (PolynomialVariableImage p R ^ n) * c := by
    have e2 : iR p R (PolynomialVariableImage p R ^ n) = AnnulusTensorVariable p R ^ n := by rw [map_pow]; rfl
    rw [e2]; linear_combination -hc
  rw [e, map_add, Lam_Xn, add_zero]

def circleQuotientLift (c : CircleQuotientByPow z n) : ArtinGalois.FrobeniusAnnulusCircle.Circ p :=
  open Classical in if c = 0 then 0 else Function.surjInv (circleQuotientMk_surjective z n) c

theorem circleQuotientLift_zero : circleQuotientLift (z := z) (n := n) 0 = 0 := by simp [circleQuotientLift]

theorem circleQuotientMk_lift (c : CircleQuotientByPow z n) : mkC z n (circleQuotientLift c) = c := by
  unfold circleQuotientLift
  split_ifs with hc
  · rw [hc, map_zero]
  · exact Function.surjInv_eq _ _

def LiftedCircleCoordinates (y : AnnulusBaseChange p R) : Idx p R →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p :=
  (Lam hn hnt hX h (tl n y)).mapRange circleQuotientLift circleQuotientLift_zero

theorem circleQuotientMk_liftedCircleCoordinates (y : AnnulusBaseChange p R) (i : Idx p R) : mkC z n (LiftedCircleCoordinates hn hnt hX h y i) = Lam hn hnt hX h (tl n y) i := by
  rw [LiftedCircleCoordinates, Finsupp.mapRange_apply, circleQuotientMk_lift]

theorem normalForm_truncationLift_of_eval_eq (y : AnnulusBaseChange p R) (t : AnnulusTensor p R) (ht : adicCompletionEval n y = Ideal.Quotient.mk _ t) :
    Lam hn hnt hX h (tl n y) = Lam hn hnt hX h t := Lam_eq_of_mk hn hnt hX h (by rw [mk_truncationLift_eq_eval, ht])

theorem cl_add (y y' : AnnulusBaseChange p R) (i : Idx p R) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h (y + y') i) (LiftedCircleCoordinates hn hnt hX h y i + LiftedCircleCoordinates hn hnt hX h y' i) := by
  rw [← circleQuotientMk_eq_iff_cong, map_add, circleQuotientMk_liftedCircleCoordinates, circleQuotientMk_liftedCircleCoordinates, circleQuotientMk_liftedCircleCoordinates,
    normalForm_truncationLift_of_eval_eq hn hnt hX h (y + y') (tl n y + tl n y') (by rw [ev_add, ← mk_truncationLift_eq_eval, ← mk_truncationLift_eq_eval, map_add]),
    map_add, Finsupp.add_apply]

theorem cl_X (y : AnnulusBaseChange p R) (i : Idx p R) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h (AnnulusBaseChangeX p R * y) i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (LiftedCircleCoordinates hn hnt hX h y i)) := by
  rw [← circleQuotientMk_eq_iff_cong, circleQuotientMk_liftedCircleCoordinates, normalForm_truncationLift_of_eval_eq hn hnt hX h _ (AnnulusTensorVariable p R * tl n y) (by rw [ev_mul, ev_annulusBaseChangeX, ← mk_truncationLift_eq_eval, map_mul]),
    normalForm_X_mul, Finsupp.mapRange_apply, ← circleQuotientMk_liftedCircleCoordinates, mulXQuotient_mk]

def circleMapSection (a : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : Q p :=
  open Classical in if a = 0 then 0 else Function.surjInv h.surj a

theorem apply_circleMapSection (a : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : Φ (circleMapSection h a) = a := by
  unfold circleMapSection
  split_ifs with ha
  · rw [ha, map_zero]
  · exact Function.surjInv_eq _ _

theorem cl_surj (hn0 : 0 < n) (x : Idx p R →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ∃ y : AnnulusBaseChange p R, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h y i) (x i) := by
  refine ⟨AdicCompletion.of _ _ (Tm (x.mapRange (circleMapSection h) (by simp [circleMapSection]))), fun i => ?_⟩
  rw [← circleQuotientMk_eq_iff_cong, circleQuotientMk_liftedCircleCoordinates, normalForm_truncationLift_of_eval_eq hn hnt hX h _ _ (ev_of _ _), normalForm_sum_eq_mapRange hn hnt hX h hn0,
    Finsupp.mapRange_apply, Finsupp.mapRange_apply, apply_circleMapSection]

theorem add_mul' (a b c : AnnulusTensor p R) : (a + b) * c = a * c + b * c := by ring
theorem zero_mul' (c : AnnulusTensor p R) : 0 * c = 0 := by ring

theorem normalForm_base_sum_mul (s : Finset ℕ) (f : ℕ → R) (u : AnnulusTensor p R) :
    Lam hn hnt hX h (iR p R (∑ k ∈ s, f k) * u) = ∑ k ∈ s, Lam hn hnt hX h (iR p R (f k) * u) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero, zero_mul', map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, add_mul', map_add, ih]

theorem Lam_natCast_mul (c : ℕ) (v : AnnulusTensor p R) : Lam hn hnt hX h ((c : AnnulusTensor p R) * v) = c • Lam hn hnt hX h v := by
  induction c with
  | zero => rw [Nat.cast_zero, zero_mul', map_zero, zero_smul]
  | succ c ih =>
    rw [show ((c + 1 : ℕ) : AnnulusTensor p R) * v = (c : AnnulusTensor p R) * v + v by push_cast; ring, map_add, ih, succ_nsmul]

theorem Lam_theta (N : ℕ) (u : AnnulusTensor p R) :
    Lam hn hnt hX h (iR p R ((1 + PolynomialVariableImage p R) ^ N) * u) =
      ∑ k ∈ Finset.range (N + 1), N.choose k • Finsupp.mapRange (mulXQuotient z n k) (map_zero _) (Lam hn hnt hX h u) := by
  rw [add_comm, add_pow, normalForm_base_sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show iR p R (PolynomialVariableImage p R ^ k * 1 ^ (N - k) * (N.choose k : R)) * u =
      ((N.choose k : ℕ) : AnnulusTensor p R) * (iR p R (PolynomialVariableImage p R ^ k) * u) by rw [one_pow, mul_one, map_mul, map_natCast]; ring,
    Lam_natCast_mul, normalForm_X_pow_mul]

theorem cl_act (g : Γ p) (y : AnnulusBaseChange p R) (i : Idx p R) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z n (LiftedCircleCoordinates hn hnt hX h (ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g y) i)
      (ArtinGalois.FrobeniusAnnulusCircle.act z n g (LiftedCircleCoordinates hn hnt hX h y i)) := by
  rw [← circleQuotientMk_eq_iff_cong, circleQuotientMk_liftedCircleCoordinates, normalForm_truncationLift_of_eval_eq hn hnt hX h _ (iR p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusTensorAction p R g (tl n y))
    (by rw [ev_mul, ev_ιQ, ev_act, map_mul]), thetaTr, Lam_theta, Lam_act, Finsupp.finsetSum_apply,
    ArtinGalois.FrobeniusAnnulusCircle.act, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← circleQuotientMk_liftedCircleCoordinates, Nat.cast_smul_eq_nsmul,
    map_nsmul, mapWQuotient_mk, mulXQuotient_mk]

end
end ArtinGaloisProofs.CircleQuotientSplitting
