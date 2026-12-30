import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.FiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open scoped Classical

variable {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {j : WeightGroup D →* A.Wax}

theorem unr_off [CanP] (h0 : AxisWeightMapUnique) (h4 : DescentsToralLevelZero) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p)
    {η : A.Wax →* (Ql B.p)ˣ} (hf : IsOfFinOrder η) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : A.IsPi η φ) (w : RamanujanSelberg.Pl D.K)
    (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) : UnrAt w φ := by
  have h := h4 B D A η (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hf) hD hS0 D.K (ArtinGaloisProofs.DescentMatchAlmostAll.mid A) φ (h101 B D A η φ hD hS0 hf hφ).1
  exact h.2.2.1 w fun hP => hw (ArtinGaloisProofs.LevelGaloisStability.p_mem (D := D.noR D.K (ArtinGaloisProofs.DescentMatchAlmostAll.mid A).1.1) hP)

theorem nat_unit (hO : CoefficientRingProperties) {q : ℕ} (hq : ¬ B.p ∣ q) : IsUnit (q : c.O) := by
  obtain ⟨_, _, -, -, hiff, -⟩ := (hO B c).1
  refine (hiff _).2 ?_
  push_cast
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((B.fp.out.coprime_iff_not_dvd).2 hq)

theorem q_not_dvd (w : RamanujanSelberg.Pl D.K) (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) : ¬ B.p ∣ Ideal.absNorm w.asIdeal := by
  intro h
  have := w.isMaximal
  have hfin : Finite (𝓞 D.K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ : Fintype (𝓞 D.K ⧸ w.asIdeal) := Fintype.ofFinite _
  let _ : Field (𝓞 D.K ⧸ w.asIdeal) := Ideal.Quotient.field _
  obtain ⟨r, hr⟩ := CharP.exists (𝓞 D.K ⧸ w.asIdeal)
  obtain ⟨n, h1, h2⟩ := FiniteField.card (𝓞 D.K ⧸ w.asIdeal) r
  have h3 : Ideal.absNorm w.asIdeal = r ^ (n : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_eq_fintype_card).trans h2
  rw [h3] at h
  have h4 : B.p = r := (Nat.prime_dvd_prime_iff_eq B.fp.out h1).1 (B.fp.out.dvd_of_dvd_pow h)
  exact hw ((Ideal.Quotient.eq_zero_iff_mem).1 (by rw [map_natCast, h4]; exact CharP.cast_eq_zero _ r))

theorem tN_qz_neg_mul_pow_eq_one (hv : A.ValIn c) (hj : Continuous j) (n : ℕ) {q : ℕ} (hq0 : IsUnit (q : c.O)) (m : ℕ) :
    tN hv j hj n (ringZPow (q : AbstractLevelHeckeAlgebra D c n) (-(m : ℤ))) * (q : A.AxisIwasawaAlgebra c) ^ m = 1 := by
  have hq : IsUnit (q : A.AxisIwasawaAlgebra c) := by simpa using hq0.map (algebraMap c.O (A.AxisIwasawaAlgebra c))
  have hu : IsUnit (q : AbstractLevelHeckeAlgebra D c n) → tN hv j hj n (Ring.inverse (q : AbstractLevelHeckeAlgebra D c n)) = Ring.inverse (q : A.AxisIwasawaAlgebra c) := by
    intro h
    obtain ⟨u, hu⟩ := h
    rw [← hu, Ring.inverse_unit, ← map_natCast (tN hv j hj n), ← hu]
    exact (Ring.inverse_unit (Units.map (tN hv j hj n).toMonoidHom u)).symm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ringZPow]
  · rw [ringZPow, if_neg (by omega), neg_neg, Int.toNat_natCast, map_pow, hu, ← mul_pow, Ring.inverse_mul_cancel _ hq, one_pow]
    simpa using hq0.map ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c))))

theorem ringZPow_zero {R : Type} [CommRing R] (x : R) : ringZPow x 0 = 1 := by simp [ringZPow]

theorem coeff_heckePolynomial_eq_ite (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : (LevelHeckePolynomial D c n w).coeff i = if i ≤ D.N then
    (-1) ^ i * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * T D c n w i
    else 0 := by
  simp [LevelHeckePolynomial, coeff_monomial]

theorem tN_coeff_Hn_eq_coeff_charpolyRev (hO : CoefficientRingProperties) (hS0 : D.S0p) (hv : A.ValIn c) (hj : Continuous j) (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) :
    tN hv j hj n ((LevelHeckePolynomial D c n w).coeff i) = (A.InducedAxisMatrix c (frob w.1)⁻¹).charpolyRev.coeff i := by
  rw [coeff_heckePolynomial_eq_ite]
  split_ifs with hi
  · have hq := nat_unit (c := c) hO (q_not_dvd w.1 (off_p hS0 n w))
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [T, dif_neg (by omega), if_pos rfl]
      simp [ringZPow_zero, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
    · have hx : ∃ m : ℕ, ((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ) = -(m : ℤ) ∧ i * (B.p - i) / 2 = m := by
        have hp := B.hp
        have h2 : 2 ∣ i * (i - 1) := (Nat.even_mul_pred_self i).two_dvd
        have h3 : i * (B.p - i) + i * (i - 1) = 2 * (i * B.b) := by
          have hi' : i ≤ B.p := hi
          have e1 : B.p - i + (i - 1) = 2 * B.b := by omega
          rw [← Nat.mul_add, e1]; ring
        refine ⟨i * (B.p - i) / 2, ?_, rfl⟩
        omega
      obtain ⟨m, hm, hm'⟩ := hx
      rw [map_mul, map_mul, map_pow, map_neg, map_one, tN_hecke_eq_val hv j hj n w i h0 hi, hm, val, hm']
      have h := tN_qz_neg_mul_pow_eq_one hv hj n hq m
      have h1 : ((-1 : A.AxisIwasawaAlgebra c) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      calc _ = ((-1 : A.AxisIwasawaAlgebra c) ^ i * (-1) ^ i) * (tN hv j hj n (ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (-(m : ℤ))) *
            ((Ideal.absNorm w.1.asIdeal : ℕ) : A.AxisIwasawaAlgebra c) ^ m) * (A.InducedAxisMatrix c (frob w.1)⁻¹).charpolyRev.coeff i := by ring
        _ = _ := by rw [h1, h, one_mul, one_mul]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt]
    refine lt_of_le_of_lt ?_ (Nat.lt_of_not_le hi)
    rw [← Matrix.reverse_charpoly]
    nontriviality A.AxisIwasawaAlgebra c
    exact ((reverse_natDegree_le _).trans_eq (Matrix.charpoly_natDegree_eq_dim _)).trans_eq (Fintype.card_fin _)

theorem charpolyRev_coeff_induced_eq_of_isFrob [CanP] (h0 : AxisWeightMapUnique) (h4 : DescentsToralLevelZero) (h104 : AxisCharacterTheorem) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions)
    (hS0 : D.S0p) (hv : A.ValIn c) {w : RamanujanSelberg.Pl D.K} (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) {P P' : Ideal Zb} {f f' : AbsGaloisRat}
    (hP : Lies P w) (hP' : Lies P' w) (hf : IsFrob D.K P f) (hf' : IsFrob D.K P' f') (i : ℕ) :
    (A.InducedAxisMatrix c f⁻¹).charpolyRev.coeff i = (A.InducedAxisMatrix c f'⁻¹).charpolyRev.coeff i := by
  refine eq_of_forall_evaluation_eq fun η hη e he => ?_
  obtain ⟨φ, hφ, -⟩ := h104 B D A η hD.1 hD.2 hS0 hη
  obtain ⟨a, ha⟩ := unr_off h0 h4 h101 hD hS0 hη hφ w hw
  have h := (h101 B D A η φ hD hS0 hη hφ).2.1 w
  rw [coeff_ev hv he (inv_mem hf.1), coeff_ev hv he (inv_mem hf'.1), ← h P f a hw hP hf ha, ← h P' f' a hw hP' hf' ha]

theorem phi_H [CanP] (hO : CoefficientRingProperties) (hS : WeightRingProperties) (h0 : AxisWeightMapUnique) (h4 : DescentsToralLevelZero) (h104 : AxisCharacterTheorem) (h101 : TwistedFormsAreAnchors)
    (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hv : A.ValIn c) (hj : Continuous j) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : Off D w) :
    A.IsInducedFrobeniusPolynomial c w ((LimitHeckePolynomial₂ D c w).map (phi hS hv j hj)) := by
  intro P f hPf i U k
  rw [coeff_map]
  filter_upwards [phi_lim hS hv hj ((LimitHeckePolynomial₂ D c w).coeff i) U k, hw] with n hn hoff
  have h1 : tN hv j hj n (((LimitHeckePolynomial₂ D c w).coeff i).at n) = (A.InducedAxisMatrix c (f n)⁻¹).charpolyRev.coeff i := by
    have h2 : ((LimitHeckePolynomial₂ D c w).coeff i).at n = (LevelHeckePolynomial D c n ⟨w n, hoff⟩).coeff i := by
      rw [LimitHeckePolynomial₂, finsetSum_coeff, Finset.sum_congr rfl (fun x _ => coeff_monomial), Finset.sum_ite_eq']
      by_cases hi : i < D.N + 1
      · exact (congrArg (fun t => bT.at t n) (if_pos (Finset.mem_range.2 hi))).trans (dif_pos hoff)
      · refine (congrArg (fun t => bT.at t n) (if_neg (fun h => hi (Finset.mem_range.1 h)))).trans ?_
        rw [coeff_heckePolynomial_eq_ite, if_neg (by omega)]; rfl
    rw [h2, tN_coeff_Hn_eq_coeff_charpolyRev hO hS0 hv hj]
    obtain ⟨P', hP', hf'⟩ := frob_spec (w n)
    exact charpolyRev_coeff_induced_eq_of_isFrob h0 h4 h104 h101 hD hS0 hv (off_p hS0 n ⟨w n, hoff⟩) hP' (hPf n).1 hf' (hPf n).2 i
  rwa [h1] at hn

end ArtinGaloisProofs.F10_one
