import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def AinfBasisElement (n : ℤ) : Q p := Y p ^ n.toNat * Z p ^ (-n).toNat

theorem Y_pow_add_mul_Z_pow_add (a b k : ℕ) : Y p ^ (k + a) * Z p ^ (k + b) =
    algebraMap (Ainf p) (Q p) (u p ^ ((p - 1) * k)) * (Y p ^ a * Z p ^ b) := by
  rw [pow_add, pow_add, pow_mul, map_pow, ← Y_mul_Z]; ring

theorem mkC (c : Ainf p) :
    (Ideal.Quotient.mk (rel p) (MvPolynomial.C c) : Q p) = algebraMap (Ainf p) (Q p) c := by
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem mk_monomial (m : Fin 2 →₀ ℕ) (c : Ainf p) :
    (Ideal.Quotient.mk (rel p) (MvPolynomial.monomial m c) : Q p) =
      algebraMap (Ainf p) (Q p) (c * u p ^ ((p - 1) * min (m 0) (m 1))) * AinfBasisElement ((m 0 : ℤ) - m 1) := by
  have hm : MvPolynomial.monomial m c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have key := Y_pow_add_mul_Z_pow_add (p := p) (m 0 - min (m 0) (m 1)) (m 1 - min (m 0) (m 1)) (min (m 0) (m 1))
  rw [Nat.add_sub_cancel' (min_le_left _ _), Nat.add_sub_cancel' (min_le_right _ _)] at key
  have e0 : ((m 0 : ℤ) - m 1).toNat = m 0 - min (m 0) (m 1) := by omega
  have e1 : (-((m 0 : ℤ) - m 1)).toNat = m 1 - min (m 0) (m 1) := by omega
  rw [hm, map_mul, map_mul, map_pow, map_pow, mkC]
  change algebraMap (Ainf p) (Q p) c * (Y p ^ m 0 * Z p ^ m 1) = _
  rw [key, AinfBasisElement, e0, e1, map_mul]; ring

theorem Q_ind {P : Q p → Prop} (hadd : ∀ a b, P a → P b → P (a + b))
    (hgen : ∀ (n : ℤ) (c : Ainf p), P (algebraMap (Ainf p) (Q p) c * AinfBasisElement n)) (q : Q p) : P q := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction f using MvPolynomial.induction_on' with
  | monomial m c => rw [mk_monomial]; exact hgen _ _
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg

def monomialCoeffs (m : Fin 2 →₀ ℕ) : Ainf p →+ (ℤ →₀ Ainf p) where
  toFun c := Finsupp.single ((m 0 : ℤ) - m 1) (c * u p ^ ((p - 1) * min (m 0) (m 1)))
  map_zero' := by rw [zero_mul, Finsupp.single_zero]
  map_add' c d := by rw [add_mul, Finsupp.single_add]

def polynomialCoeffs : Pre p →+ (ℤ →₀ Ainf p) :=
  (Finsupp.liftAddHom (monomialCoeffs (p := p))).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := Ainf p) (M := Fin 2 →₀ ℕ)).toAddMonoidHom

theorem polynomialCoeffs_monomial (m : Fin 2 →₀ ℕ) (c : Ainf p) :
    polynomialCoeffs (MvPolynomial.monomial m c) = monomialCoeffs m c := by
  simp [polynomialCoeffs, MvPolynomial.monomial]

theorem polynomialCoeffs_rel (f : Pre p) :
    polynomialCoeffs (f * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u p ^ (p - 1)))) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have h1 : MvPolynomial.monomial m c * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u p ^ (p - 1))) =
        MvPolynomial.monomial (m + (Finsupp.single 0 1 + Finsupp.single 1 1)) c -
          MvPolynomial.monomial m (c * u p ^ (p - 1)) := by
      rw [mul_sub, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        MvPolynomial.C_apply, MvPolynomial.monomial_mul, mul_one, mul_one, add_zero]
    have i0 : ((m + (Finsupp.single 0 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 0 = m 0 + 1 := by simp
    have i1 : ((m + (Finsupp.single 0 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 1 = m 1 + 1 := by simp
    rw [h1, map_sub, polynomialCoeffs_monomial, polynomialCoeffs_monomial, sub_eq_zero]
    simp only [monomialCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, i0, i1]
    have e1 : ((m 0 + 1 : ℕ) : ℤ) - ((m 1 + 1 : ℕ) : ℤ) = (m 0 : ℤ) - m 1 := by push_cast; ring
    rw [e1, Nat.add_min_add_right, mul_add, mul_one, pow_add]
    congr 1; ring
  | add f g hf hg => rw [add_mul, map_add, hf, hg, add_zero]

def cf : Q p →+ (ℤ →₀ Ainf p) :=
  QuotientAddGroup.lift (rel p).toAddSubgroup polynomialCoeffs fun f hf => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    exact polynomialCoeffs_rel a

theorem coeffs_mk (f : Pre p) : cf (Ideal.Quotient.mk _ f) = polynomialCoeffs f := rfl

def mB (n : ℤ) : Fin 2 →₀ ℕ := Finsupp.single 0 n.toNat + Finsupp.single 1 (-n).toNat

theorem gen_mk (n : ℤ) (c : Ainf p) :
    algebraMap (Ainf p) (Q p) c * AinfBasisElement n = Ideal.Quotient.mk (rel p) (MvPolynomial.monomial (mB n) c) := by
  have h0 : mB n 0 = n.toNat := by simp [mB]
  have h1 : mB n 1 = (-n).toNat := by simp [mB]
  rw [mk_monomial, h0, h1, show min n.toNat (-n).toNat = 0 by omega, mul_zero, pow_zero, mul_one,
    show ((n.toNat : ℕ) : ℤ) - ((-n).toNat : ℕ) = n by omega]

theorem coeffs_algebraMap_mul_basis (n : ℤ) (c : Ainf p) : cf (algebraMap (Ainf p) (Q p) c * AinfBasisElement n) = Finsupp.single n c := by
  have h0 : mB n 0 = n.toNat := by simp [mB]
  have h1 : mB n 1 = (-n).toNat := by simp [mB]
  rw [gen_mk, coeffs_mk, polynomialCoeffs_monomial]
  simp only [monomialCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0, h1]
  rw [show min n.toNat (-n).toNat = 0 by omega, mul_zero, pow_zero, mul_one,
    show ((n.toNat : ℕ) : ℤ) - ((-n).toNat : ℕ) = n by omega]

def nf : (ℤ →₀ Ainf p) →+ Q p :=
  Finsupp.liftAddHom fun n => (AddMonoidHom.mulRight (AinfBasisElement n)).comp (algebraMap (Ainf p) (Q p)).toAddMonoidHom

theorem nf_single (n : ℤ) (c : Ainf p) : nf (Finsupp.single n c) = algebraMap (Ainf p) (Q p) c * AinfBasisElement n := by
  simp [nf]

theorem normalForm_coeffs (q : Q p) : nf (cf q) = q := by
  induction q using Q_ind with
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hgen n c => rw [coeffs_algebraMap_mul_basis, nf_single]

theorem coeffs_p_mul (q : Q p) : cf ((p : Q p) * q) = p • cf q := by
  rw [← nsmul_eq_mul, map_nsmul]

theorem Q_p_torsionFree (q : Q p) (h : (p : Q p) * q = 0) : q = 0 := by
  have h1 : p • cf q = 0 := by rw [← coeffs_p_mul, h, map_zero]
  have h2 : cf q = 0 := by
    refine Finsupp.ext fun n => ?_
    have := congrArg (fun f => f n) h1
    simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (WittVector.p_nonzero p (Fl p))
    · simpa using h3
  rw [← normalForm_coeffs q, h2, map_zero]

theorem X_gen (n : ℤ) (c : Ainf p) : X p * (algebraMap (Ainf p) (Q p) c * AinfBasisElement n) =
    algebraMap (Ainf p) (Q p) (c * (if 0 ≤ n then u p else u p ^ p)) * AinfBasisElement (n + 1) := by
  rcases le_or_gt 0 n with h | h
  · rw [if_pos h]
    simp only [AinfBasisElement]
    rw [show (n + 1).toNat = n.toNat + 1 by omega, show (-(n + 1)).toNat = (-n).toNat by omega, X, map_mul]
    ring
  · rw [if_neg (not_le.2 h)]
    simp only [AinfBasisElement]
    rw [show (n + 1).toNat = n.toNat by omega, show (-n).toNat = (-(n + 1)).toNat + 1 by omega, X, map_mul,
      map_pow]
    have hz := Y_mul_Z p
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hu : algebraMap (Ainf p) (Q p) (u p) * algebraMap (Ainf p) (Q p) (u p ^ (p - 1)) =
        algebraMap (Ainf p) (Q p) (u p) ^ p := by
      rw [← map_mul, ← map_pow, ← pow_succ', Nat.sub_add_cancel hp1]
    linear_combination (algebraMap (Ainf p) (Q p) (u p) * algebraMap (Ainf p) (Q p) c * Y p ^ n.toNat *
      Z p ^ (-(n + 1)).toNat) * hz + (algebraMap (Ainf p) (Q p) c * Y p ^ n.toNat * Z p ^ (-(n + 1)).toNat) * hu

theorem act_C (g : Γ p) (a : Ainf p) : annulusGaloisAction p g (algebraMap (Ainf p) (Q p) a) = algebraMap (Ainf p) (Q p) (σA g a) := by
  rw [← mkC, annulusGaloisAction_mk, actPre_C, mkC]

theorem act_gen (g : Γ p) (n : ℤ) (c : Ainf p) : annulusGaloisAction p g (algebraMap (Ainf p) (Q p) c * AinfBasisElement n) =
    algebraMap (Ainf p) (Q p) (σA g c * tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) ^ n.toNat *
      (tm (ratio p g : Fl p) ^ p) ^ (-n).toNat) * AinfBasisElement n := by
  have hY : annulusGaloisAction p g (Y p) = algebraMap (Ainf p) (Q p) (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * Y p := by
    rw [Y, annulusGaloisAction_mk, actPre_X_zero, map_mul, mkC]
  have hZ : annulusGaloisAction p g (Z p) = algebraMap (Ainf p) (Q p) (tm (ratio p g : Fl p) ^ p) * Z p := by
    rw [Z, annulusGaloisAction_mk, actPre_X1, map_mul, mkC]
  simp only [AinfBasisElement]
  rw [map_mul, map_mul, map_pow, map_pow, act_C, hY, hZ]
  simp only [map_mul, map_pow]
  ring

theorem poly_gen (n : ℕ) (a : ℤ_[p]) : algebraMap (Polynomial ℤ_[p]) (Q p) (Polynomial.monomial n a) =
    algebraMap (Ainf p) (Q p) (algebraMap ℤ_[p] (Ainf p) a * u p ^ n) * AinfBasisElement n := by
  rw [algebraMap_annulus_eq_aeval, Polynomial.aeval_monomial, AinfBasisElement, show ((n : ℤ)).toNat = n by omega,
    show (-(n : ℤ)).toNat = 0 by omega, pow_zero, mul_one, X, mul_pow, map_mul, map_pow,
    IsScalarTower.algebraMap_apply ℤ_[p] (Ainf p) (Q p)]
  ring

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
