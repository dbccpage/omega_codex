import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.CommonZero

noncomputable section

namespace PadicSections
namespace G
namespace HomogeneousCoefficientMap

open MvPolynomial

theorem exists_ne_zero_common_zero_of_card_lt (k : Type) [Field k] [IsAlgClosed k] {σ ι : Type} [Fintype σ] [Fintype ι]
    (f : ι → MvPolynomial σ k) (hr : Fintype.card ι < Fintype.card σ)
    (h0 : ∀ i, MvPolynomial.constantCoeff (f i) = 0) :
    ∃ x : σ → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  let eσ := Fintype.equivFin σ
  let eι := Fintype.equivFin ι
  obtain ⟨x, hx, hxz⟩ := PolynomialIdealHeight.exists_ne_zero_common_zero_of_lt k (Fintype.card σ) (Fintype.card ι)
    (fun j => rename eσ (f (eι.symm j))) hr (fun j => by simp [constantCoeff_rename, h0])
  refine ⟨x ∘ eσ, ?_, fun i => ?_⟩
  · intro h
    apply hx
    funext j
    have := congrFun h (eσ.symm j)
    simpa using this
  · have := hxz (eι i)
    simpa [eval_rename] using this

def mvPolynomialMapFunctional {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A] (φ : A →ₗ[R] R)
    (Q : MvPolynomial τ A) : MvPolynomial τ R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (α := τ →₀ ℕ) φ φ.map_zero (AddMonoidAlgebra.coeff Q))

theorem coeff_mapR {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A]
    (φ : A →ₗ[R] R) (Q : MvPolynomial τ A) (d : τ →₀ ℕ) :
    coeff d (mvPolynomialMapFunctional φ Q) = φ (coeff d Q) := rfl

theorem mvPolynomialMapFunctional_add {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A]
    (φ : A →ₗ[R] R) (P Q : MvPolynomial τ A) :
    mvPolynomialMapFunctional φ (P + Q) = mvPolynomialMapFunctional φ P + mvPolynomialMapFunctional φ Q := by
  ext d; simp [coeff_mapR]

theorem mvPolynomialMapFunctional_monomial {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A]
    (φ : A →ₗ[R] R) (d : τ →₀ ℕ) (a : A) :
    mvPolynomialMapFunctional φ (monomial d a) = monomial d (φ a) := by
  classical
  ext e
  rw [coeff_mapR, CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem map_eval_eq_eval_mvPolynomialMapFunctional {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A]
    (φ : A →ₗ[R] R) (Q : MvPolynomial τ A) (y : τ → R) :
    φ (eval (fun i => algebraMap R A (y i)) Q) = eval y (mvPolynomialMapFunctional φ Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [mvPolynomialMapFunctional_monomial, eval_monomial, eval_monomial]
    have : (d.prod fun n e => (algebraMap R A (y n)) ^ e) = algebraMap R A (d.prod fun n e => y n ^ e) := by
      rw [map_finsuppProd]; simp [map_pow]
    rw [this, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, mvPolynomialMapFunctional_add, map_add]

theorem isHom_mapR {R A τ : Type} [CommRing R] [CommRing A] [Algebra R A]
    (φ : A →ₗ[R] R) {Q : MvPolynomial τ A} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (mvPolynomialMapFunctional φ Q).IsHomogeneous n := by
  intro d hd
  apply hQ
  intro h
  apply hd
  (first | (unfold MvPolynomial.coeff at *; (rw [coeff_mapR, h, map_zero])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_mapR, h, map_zero])) | ((first | rewrite [coeff_mapR] | (unfold MvPolynomial.coeff; rewrite [coeff_mapR]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_mapR]) | (have hh_ := coeff_mapR; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_mapR; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_mapR] | simp only [coeff_mapR] | skip); (first | rewrite [h] | (unfold MvPolynomial.coeff; rewrite [h]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [h]) | (have hh_ := h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [h] | simp only [h] | skip); (first | rewrite [map_zero] | (unfold MvPolynomial.coeff; rewrite [map_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [map_zero]) | (have hh_ := map_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @map_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [map_zero] | simp only [map_zero] | skip); (try with_reducible rfl)))

theorem constantCoeff_eq_zero_of_isHomogeneous {R τ : Type} [CommRing R] {Q : MvPolynomial τ R} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (hn : 0 < n) : constantCoeff Q = 0 := by
  rw [constantCoeff_eq]
  apply hQ.coeff_eq_zero
  simp only [map_zero]; omega

end HomogeneousCoefficientMap
end G
end PadicSections
