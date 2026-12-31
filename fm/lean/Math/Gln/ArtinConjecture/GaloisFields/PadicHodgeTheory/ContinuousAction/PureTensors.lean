import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ContinuousAction.CompletionMap
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct
namespace ArtinGaloisProofs.ContinuousActionOnCompletion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem annulusAction_algebraMap (g : Γ p) (a : Ainf p) :
    annulusGaloisAction p g (algebraMap (Ainf p) (Q p) a) = algebraMap (Ainf p) (Q p) (σA g a) := by
  rw [← Ideal.Quotient.mk_algebraMap, annulusGaloisAction_mk, MvPolynomial.algebraMap_eq, actPre_C,
    ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem annulusAction_Y (g : Γ p) :
    annulusGaloisAction p g (Y p) = algebraMap (Ainf p) (Q p) (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * Y p := by
  rw [Y, annulusGaloisAction_mk, actPre_X_zero, map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem annulusAction_Z (g : Γ p) :
    annulusGaloisAction p g (Z p) = algebraMap (Ainf p) (Q p) (tm (ratio p g : Fl p) ^ p) * Z p := by
  rw [Z, annulusGaloisAction_mk, actPre_X1, map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem u_pow : algebraMap (Ainf p) (Q p) (u p) ^ p = X p * Z p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [X, mul_assoc, Y_mul_Z, ← map_mul, ← map_pow, ← pow_succ', Nat.sub_add_cancel hp1]

theorem tm_sub_one_mem_J0_pow (N : ℕ) {x : Fl p} (h : pb p ^ (N * p ^ N) ∣ x - 1) : tm x - 1 ∈ J0 p ^ N := by
  refine coeff_J ((coeff_congr _ _ _ _).1 fun i _ => ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero]; exact h
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hi, WittVector.one_coeff_eq_of_pos _ _ _ hi, sub_zero]
    exact dvd_zero _

theorem ratio_near (M : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ U,
    pb p ^ M ∣ (ratio p h : Fl p) - 1 ∧ pb p ^ M ∣ (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) - 1 := by
  obtain ⟨U, hU, hh⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub (pb p) (M + 1)
  refine ⟨U, hU, fun h hmem => ?_⟩
  have e := hh h hmem
  have e2 : σF h (pb p) - pb p = pb p * ((ratio p h : Fl p) - 1) := by
    have := good p h
    simp only [tiltOfP] at this
    rw [this]; ring
  rw [e2, pow_succ, mul_comm (pb p ^ M)] at e
  have d1 : pb p ^ M ∣ (ratio p h : Fl p) - 1 := (mul_dvd_mul_iff_left PadicHodge.pFlat_ne_zero₇).1 e
  refine ⟨d1, ?_⟩
  have e3 : (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) - 1 =
      -(((ratio p h : Fl p) - 1) * (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p)) := by
    have hv : (ratio p h : Fl p) * (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
    linear_combination hv
  rw [e3]
  exact (dvd_neg).2 (d1.mul_right _)

section R
variable (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

def jq : Q p →+* AnnulusTensor p R :=
  (Algebra.TensorProduct.includeRight : Q p →ₐ[Polynomial ℤ_[p]] AnnulusTensor p R).toRingHom

theorem jq_eq_one_tmul (q : Q p) : jq R q = (1 : R) ⊗ₜ q := rfl

theorem jq_X_eq_XQ : jq R (X p) = AnnulusTensorVariable p R := by
  rw [jq_eq_one_tmul, AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one, ← algebraMap_annulus_X, ← Algebra.TensorProduct.algebraMap_apply',
    Algebra.TensorProduct.algebraMap_apply]
  rfl

theorem p_mem (hX : PolynomialVariableImage p R ∣ (p : R)) : (p : AnnulusTensor p R) ∈ Ideal.span {AnnulusTensorVariable p R} := by
  obtain ⟨c, hc⟩ := hX
  refine (Ideal.mem_span_singleton' (α := AnnulusTensor p R)).2 ⟨iR p R c, ?_⟩
  rw [← map_natCast (iR p R), hc, map_mul]
  exact mul_comm (iR p R c) (iR p R (PolynomialVariableImage p R))

theorem mem_mul_right' {I : Ideal (AnnulusTensor p R)} (a b : AnnulusTensor p R) (h : a ∈ I) : a * b ∈ I := by
  rw [show a * b = b * a from mul_comm a b]; exact I.mul_mem_left b h

theorem J_mem (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) {a : Ainf p} (ha : a ∈ J0 p ^ (k + p * k)) :
    jq R (algebraMap (Ainf p) (Q p) a) ∈ Ideal.span {AnnulusTensorVariable p R} ^ k := by
  obtain ⟨y, z, rfl⟩ := exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow ha
  have hu : jq R (algebraMap (Ainf p) (Q p) (tm (pb p))) ^ p ∈ Ideal.span {AnnulusTensorVariable p R} := by
    rw [← map_pow, show tm (pb p) = u p from rfl, u_pow, map_mul, jq_X_eq_XQ]
    exact mem_mul_right' R _ _ (Ideal.subset_span rfl)
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [pow_mul]
  exact add_mem (mem_mul_right' R _ _ (Ideal.pow_mem_pow (p_mem R hX) k))
    (mem_mul_right' R _ _ (Ideal.pow_mem_pow hu k))

def Good (k : ℕ) (q : Q p) : Prop :=
  ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ U, jq R (annulusGaloisAction p h q - q) ∈ Ideal.span {AnnulusTensorVariable p R} ^ k

theorem good_add {k : ℕ} {a b : Q p} (ha : Good R k a) (hb : Good R k b) : Good R k (a + b) := by
  obtain ⟨U, hU, h1⟩ := ha
  obtain ⟨V, hV, h2⟩ := hb
  refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun h hh => ?_⟩
  have e : annulusGaloisAction p h (a + b) - (a + b) = (annulusGaloisAction p h a - a) + (annulusGaloisAction p h b - b) := by rw [map_add]; ring
  rw [e, map_add]
  exact add_mem (h1 h (Subgroup.mem_inf.1 hh).1) (h2 h (Subgroup.mem_inf.1 hh).2)

theorem good_mul {k : ℕ} {a b : Q p} (ha : Good R k a) (hb : Good R k b) : Good R k (a * b) := by
  obtain ⟨U, hU, h1⟩ := ha
  obtain ⟨V, hV, h2⟩ := hb
  refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun h hh => ?_⟩
  have e : annulusGaloisAction p h (a * b) - a * b = annulusGaloisAction p h a * (annulusGaloisAction p h b - b) + (annulusGaloisAction p h a - a) * b := by
    rw [map_mul]; ring
  rw [e, map_add, map_mul, map_mul]
  exact add_mem (Ideal.mul_mem_left _ _ (h2 h (Subgroup.mem_inf.1 hh).2))
    (mem_mul_right' R _ _ (h1 h (Subgroup.mem_inf.1 hh).1))

variable {R} in
theorem good_alg (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) (a : Ainf p) : Good R k (algebraMap (Ainf p) (Q p) a) := by
  obtain ⟨U, hU, h1⟩ := A_cont a (k + p * k)
  refine ⟨U, hU, fun h hh => ?_⟩
  rw [annulusAction_algebraMap, ← map_sub]
  exact J_mem R hX k (h1 h hh)

variable {R} in
theorem good_Y (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) : Good R k (Y p) := by
  obtain ⟨U, hU, h1⟩ := ratio_near (p := p) ((k + p * k) * p ^ (k + p * k))
  refine ⟨U, hU, fun h hh => ?_⟩
  rw [annulusAction_Y, ← sub_one_mul, ← map_one (algebraMap (Ainf p) (Q p)), ← map_sub, map_mul]
  exact mem_mul_right' R _ _ (J_mem R hX k (tm_sub_one_mem_J0_pow _ (h1 h hh).2))

variable {R} in
theorem good_Z (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) : Good R k (Z p) := by
  obtain ⟨U, hU, h1⟩ := ratio_near (p := p) ((k + p * k) * p ^ (k + p * k))
  refine ⟨U, hU, fun h hh => ?_⟩
  rw [annulusAction_Z, ← sub_one_mul, ← map_one (algebraMap (Ainf p) (Q p)), ← map_sub, map_mul]
  refine mem_mul_right' R _ _ (J_mem R hX k ?_)
  have := tm_sub_one_mem_J0_pow _ (h1 h hh).1
  have e : tm (ratio p h : Fl p) ^ p - 1 =
      (tm (ratio p h : Fl p) - 1) * ∑ i ∈ Finset.range p, tm (ratio p h : Fl p) ^ i := by
    rw [mul_comm, geom_sum_mul]
  rw [e]
  exact Ideal.mul_mem_right _ _ this

variable {R} in
theorem good_all (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) (q : Q p) : Good R k q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    exact good_alg hX k a
  | add a b ha hb => rw [map_add]; exact good_add R ha hb
  | mul_X a i ha =>
    rw [map_mul]
    refine good_mul R ha ?_
    fin_cases i
    · exact good_Y hX k
    · exact good_Z hX k
end R

end
end ArtinGaloisProofs.ContinuousActionOnCompletion
