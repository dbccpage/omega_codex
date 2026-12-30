import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.RyserInterchange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem mul_left_cancel_of_dvd_prime (hA : PadicHodge.Coef p A) {d : A} (hd : d ∣ (p : A)) {x y : AinfWithCoefficients p A} (h : aR p A d * x = aR p A d * y) :
    x = y := by
  have hu : IsUnit (rB p A (aR p A d)) :=
    isUnit_of_dvd_unit (by simpa using map_dvd ((rB p A).comp (aR p A)) hd) (isUnit_p_bmaxPlus (p := p) (A := A))
  refine (PadicHodge.max A hA).inj (hu.mul_left_cancel ?_)
  rw [← map_mul, h, map_mul]

theorem dvd_descend (hA : PadicHodge.Coef p A) {d a : A} (hd : d ∣ (p : A)) {b : Ainf p} (hb : b.coeff 0 ≠ 0)
    (h : aR p A d ∣ iR p A b * aR p A a) : d ∣ a := by
  obtain ⟨I, c, hc⟩ := exists_completedAinf_tilt_coordinates hA d hd
  obtain ⟨r, hr⟩ : aR p A d ∣ aR p A a := (hc.ker _).1 (funext fun i => by
    have := congrFun ((hc.ker _).2 h) i
    rw [hc.lin] at this
    exact (mul_eq_zero.1 this).resolve_left hb)
  have φa : ∀ a, (mφ p A).R (aR p A a) = aR p A a := fun a => Mor.morphism_map_coeff _ a
  have hφ : (mφ p A).R r = r := mul_left_cancel_of_dvd_prime hA hd (by
    have := congrArg (mφ p A).R hr
    rw [map_mul, φa, φa] at this
    rw [← this, hr])
  obtain ⟨J, e, c', hc'⟩ := (PadicHodge.coord A hA).ex
  obtain ⟨a', rfl⟩ := (hc'.coef r).1 fun i => (ai (p := p)).fix _ (by
    have := hc'.mor (mφ p A) rfl r i
    rw [hφ] at this
    exact this.symm)
  exact ⟨a', (PadicHodge.coord A hA).inj (by rw [hr, map_mul])⟩

theorem pow_dvd_descend (hA : PadicHodge.Coef p A) {d : A} (hd : d ∣ (p : A)) {b : Ainf p} (hb : b.coeff 0 ≠ 0) (k : ℕ) (a : A)
    (h : (p : AinfWithCoefficients p A) ^ k * aR p A d ∣ iR p A b * aR p A a) : (p : A) ^ k * d ∣ a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at h ⊢
    exact dvd_descend hA hd hb h
  | succ k ih =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨a', rfl⟩ : (p : A) ∣ a := dvd_descend hA dvd_rfl hb
      ⟨(p : AinfWithCoefficients p A) ^ k * aR p A d * w, by rw [hw, map_natCast]; ring⟩
    rw [pow_succ', mul_assoc]
    refine mul_dvd_mul_left _ (ih a' ⟨w, mul_left_cancel_of_dvd_prime hA dvd_rfl ?_⟩)
    rw [map_mul] at hw
    rw [map_natCast] at hw ⊢
    linear_combination hw

omit [Fact p.Prime] [Algebra ℤ_[p] A] in
theorem isUnit_one_add_smul {d : A} (hd : d ∈ (⊥ : Ideal A).jacobson) (w : Matrix (Fin n) (Fin n) A) :
    IsUnit (1 + d • w) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ideal.isUnit_of_sub_one_mem_jacobson_bot _ ?_
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply, PadicHodge.map_smul_one,
    Ideal.Quotient.eq_zero_iff_mem.2 hd]
  simp

theorem res_core (hA : PadicHodge.Coef p A) {d : A} (hd : d ∣ (p : A)) (hd' : ∃ k, (p : A) ∣ d ^ k) {b : Ainf p}
    (hb : b.coeff 0 ≠ 0) (Z Z' Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (hY : Z' * Y = iR p A b • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))) (hZ : ∀ i j, aR p A d ∣ (Z - Z') i j)
    (c : Matrix (Fin n) (Fin n) A) (k : ℕ) (hc : (p : AinfWithCoefficients p A) ^ k • Z = c.map (aR p A) * Z') :
    ∃ r : GL (Fin n) A, (∀ i j, d ∣ (r.val - 1) i j) ∧ c = (p : A) ^ k • r.val := by
  choose V hV using hZ
  have e : Z = aR p A d • Matrix.of V + Z' := sub_eq_iff_eq_add.1 (Matrix.ext hV)
  have e' : ((p : AinfWithCoefficients p A) ^ k • Z) * Y = c.map (aR p A) * Z' * Y := by rw [hc]
  rw [Matrix.mul_assoc, Matrix.smul_mul, e, Matrix.add_mul, hY, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one] at e'
  have hw : ∀ i j, (p : A) ^ k * d ∣ c i j - (p : A) ^ k * (1 : Matrix (Fin n) (Fin n) A) i j := fun i j => by
    refine pow_dvd_descend hA hd hb k _ ⟨(Matrix.of V * Y) i j, ?_⟩
    have h1 := congrFun (congrFun e' i) j
    have h2 : aR p A ((1 : Matrix (Fin n) (Fin n) A) i j) = (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.map_apply] at h1
    rw [map_sub, map_mul, map_pow, map_natCast, h2]
    linear_combination -h1
  choose w hw using hw
  have := hA.2
  obtain ⟨m, hm⟩ := hd'
  obtain ⟨r, hr⟩ := isUnit_one_add_smul (d := d) (Ideal.isRadical_jacobson _
    ⟨m, IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)}) (Ideal.mem_span_singleton.2 hm)⟩) (Matrix.of w)
  refine ⟨r, fun i j => ⟨w i j, by simp [hr]⟩, Matrix.ext fun i j => ?_⟩
  simp only [hr, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.of_apply]
  linear_combination hw i j

theorem coeff_zero_frobenius_mu_pow_ne_zero (g : PadicHodge.Γ p) (k : ℕ) : (φA (σA g (mu1 p ^ k))).coeff 0 ≠ 0 := by
  have h0 : WittVector.constantCoeff (mu1 p) ≠ 0 := by
    show WittVector.constantCoeff (tm (ep p) - 1) ≠ 0
    rw [map_sub, map_one, sub_ne_zero]
    intro h
    have h : ep p = 1 := h
    exact (fl1 (p := p)).ep.2 (by rw [h]; simp)
  show σF g (WittVector.constantCoeff (mu1 p ^ k)) ^ p ≠ 0
  refine pow_ne_zero _ ((map_ne_zero_iff _ (σF_injective g)).2 ?_)
  rw [map_pow]
  exact pow_ne_zero _ h0

theorem resFam (hA : PadicHodge.Coef p A) {d : A} (hd : d ∣ (p : A)) (hd' : ∃ k, (p : A) ∣ d ^ k)
    (Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (X : GL (Fin n) (BmaxPlusWithCoefficients p A)) (k : ℕ)
    (hZY : Z * Y = iR p A (mu1 p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))) (g : PadicHodge.Γ p)
    (hX : X.val.map (mσ A g).B = X.val) (hZg : ∀ i j, aR p A d ∣ (Z.map (mσ A g).R - Z) i j)
    (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (hP : P = (Z.map (mφ p A).R).map (rB p A) * X.val)
    (c : Matrix (Fin n) (Fin n) A) (m : ℕ)
    (hc : (p : BmaxPlusWithCoefficients p A) ^ m • P = c.map ((rB p A).comp (aR p A)) * P.map (mσ A g).B) :
    ∃ r : GL (Fin n) A, (∀ i j, d ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * P.map (mσ A g).B = P := by
  have gP : P.map (mσ A g).B = ((Z.map (mσ A g).R).map (mφ p A).R).map (rB p A) * X.val := by
    rw [hP, Matrix.map_mul, hX]; congr 1
    ext i j; simp only [Matrix.map_apply]; rw [Mor.morphism_map_toBmax, σR_φR]
  obtain ⟨r, h1, h2⟩ := res_core hA hd hd' (coeff_zero_frobenius_mu_pow_ne_zero g k) (Z.map (mφ p A).R) ((Z.map (mσ A g).R).map (mφ p A).R)
    ((Y.map (mσ A g).R).map (mφ p A).R) (by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZY, ← map_pow, PadicHodge.map_smul_one, PadicHodge.map_smul_one, Mor.morphism_map_ainf, Mor.morphism_map_ainf,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
      rfl)
    (fun i j => by
      have := map_dvd (mφ p A).R (hZg i j)
      rw [show (mφ p A).R (aR p A d) = aR p A d from Mor.morphism_map_coeff _ _, Matrix.sub_apply, map_sub] at this
      exact dvd_sub_comm.1 this) c m (by
      refine Matrix.map_injective (PadicHodge.max A hA).inj (X.isUnit.mul_right_cancel ?_)
      dsimp only
      rw [Matrix.map_mul, PadicHodge.map_smul_one, map_pow, map_natCast, Matrix.smul_mul, ← hP, Matrix.mul_assoc, ← gP, hc]
      rfl)
  refine ⟨r, h1, ?_⟩
  rw [h2, PadicHodge.map_smul_one, map_pow, map_natCast, Matrix.smul_mul] at hc
  exact (((isUnit_p_bmaxPlus (p := p) (A := A)).pow m).smul_left_cancel.1 hc).symm

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
