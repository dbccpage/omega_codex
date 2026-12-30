import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.SplitExactSequence
set_option autoImplicit false
open scoped BigOperators TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA Module

section B1
variable {B : Type} [CommRing B] {j : ℕ}

def rel (P : Fin j → Polynomial B) : Ideal (MvPolynomial (Fin j) B) :=
  Ideal.span (Set.range fun k => Polynomial.aeval (MvPolynomial.X k) (P k))

abbrev B1 (P : Fin j → Polynomial B) := MvPolynomial (Fin j) B ⧸ rel P

def yv (P : Fin j → Polynomial B) (k : Fin j) : B1 P := Ideal.Quotient.mk _ (MvPolynomial.X k)

lemma aeval_yv_eq_zero (P : Fin j → Polynomial B) (k : Fin j) : Polynomial.aeval (yv P k) (P k) = 0 := by
  have : yv P k = Ideal.Quotient.mkₐ B (rel P) (MvPolynomial.X k) := rfl
  rw [this, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨k, rfl⟩

lemma rel_ker (P : Fin j → Polynomial B) {A : Type} [CommRing A] [Algebra B A] (a : Fin j → A)
    (ha : ∀ k, Polynomial.aeval (a k) (P k) = 0) : ∀ x ∈ rel P, MvPolynomial.aeval a x = 0 := by
    intro x hx
    have : rel P ≤ RingHom.ker (MvPolynomial.aeval (R := B) a) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, ha]
    exact this hx

def liftB1 (P : Fin j → Polynomial B) {A : Type} [CommRing A] [Algebra B A] (a : Fin j → A)
    (ha : ∀ k, Polynomial.aeval (a k) (P k) = 0) : B1 P →ₐ[B] A :=
  Ideal.Quotient.liftₐ (rel P) (MvPolynomial.aeval a) (rel_ker P a ha)

lemma liftB1_apply_generator (P : Fin j → Polynomial B) {A : Type} [CommRing A] [Algebra B A] (a : Fin j → A)
    (ha : ∀ k, Polynomial.aeval (a k) (P k) = 0) (k : Fin j) : liftB1 P a ha (yv P k) = a k := by
  change MvPolynomial.aeval a (MvPolynomial.X k) = a k
  exact MvPolynomial.aeval_X _ _

def toTens (P : Fin j → Polynomial B) : B1 P →ₐ[B] ⨂[B] k, AdjoinRoot (P k) :=
  liftB1 P (fun k => PiTensorProduct.singleAlgHom k (AdjoinRoot.root (P k))) (by
    intro k
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])

def ofTens (P : Fin j → Polynomial B) : (⨂[B] k, AdjoinRoot (P k)) →ₐ[B] B1 P :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra B (Fin j) (B1 P)).compLinearMap
      (fun k => (AdjoinRoot.liftAlgHom (P k) (Algebra.ofId B (B1 P)) (yv P k) (by simpa [Polynomial.aeval_def] using aeval_yv_eq_zero P k)).toLinearMap))
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

lemma ofTens_single (P : Fin j → Polynomial B) (k : Fin j) :
    ofTens P (PiTensorProduct.singleAlgHom k (AdjoinRoot.root (P k))) = yv P k := by
  simp only [ofTens, PiTensorProduct.singleAlgHom_apply]
  erw [PiTensorProduct.liftAlgHom_apply]
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hl; simp [Pi.mulSingle_eq_of_ne hl]
  · simp

def tensEquiv (P : Fin j → Polynomial B) : B1 P ≃ₐ[B] ⨂[B] k, AdjoinRoot (P k) :=
  AlgEquiv.ofAlgHom (toTens P) (ofTens P)
    (PiTensorProduct.algHom_ext fun k => AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_comp]
      rw [ofTens_single, toTens, liftB1_apply_generator]))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun k => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have : Ideal.Quotient.mkₐ B (rel P) (MvPolynomial.X k) = yv P k := rfl
      rw [this, toTens, liftB1_apply_generator, ofTens_single]))

lemma B1_free (P : Fin j → Polynomial B) (hP : ∀ k, (P k).Monic) :
    Module.Free B (B1 P) ∧ Module.Finite B (B1 P) := by
  let b := Basis.piTensorProduct fun k => (AdjoinRoot.powerBasis' (hP k)).basis
  have h1 : Module.Free B (⨂[B] k, AdjoinRoot (P k)) := Module.Free.of_basis b
  have h2 : Module.Finite B (⨂[B] k, AdjoinRoot (P k)) := Module.Finite.of_basis b
  exact ⟨Module.Free.of_equiv (tensEquiv P).symm.toLinearEquiv,
    Module.Finite.equiv (tensEquiv P).symm.toLinearEquiv⟩

lemma rel_le (P : Fin j → Polynomial B) (γB : B →+* B) (hinv : ∀ k, (P k).map γB = P k) :
    rel P ≤ (rel P).comap (MvPolynomial.map γB) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have : MvPolynomial.map γB (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin j) B) (P k)) =
        Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin j) B) (P k) := by
      conv_rhs => rw [← hinv k]
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
        MvPolynomial.map_X]
      congr 1
      ext x; simp
    rw [this]
    exact Ideal.subset_span ⟨k, rfl⟩

def relationAlgebraMap (P : Fin j → Polynomial B) (γB : B →+* B) (hinv : ∀ k, (P k).map γB = P k) : B1 P →+* B1 P :=
  Ideal.quotientMap (rel P) (MvPolynomial.map γB) (rel_le P γB hinv)

lemma relationAlgebraMap_algebraMap (P : Fin j → Polynomial B) (γB : B →+* B) (hinv : ∀ k, (P k).map γB = P k) (x : B) :
    relationAlgebraMap P γB hinv (algebraMap B (B1 P) x) = algebraMap B (B1 P) (γB x) := by
  show Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C x)) = Ideal.Quotient.mk _ (MvPolynomial.C (γB x))
  rw [Ideal.quotientMap_mk, MvPolynomial.map_C]

lemma relationAlgebraMap_generator (P : Fin j → Polynomial B) (γB : B →+* B) (hinv : ∀ k, (P k).map γB = P k) (k : Fin j) :
    relationAlgebraMap P γB hinv (yv P k) = yv P k := by
  unfold relationAlgebraMap yv
  rw [Ideal.quotientMap_mk, MvPolynomial.map_X]

lemma map_lift_eq_lift_relationAlgebraMap (P : Fin j → Polynomial B) (γB : B →+* B) (hinv : ∀ k, (P k).map γB = P k)
    {A : Type} [CommRing A] [Algebra B A] (a : Fin j → A)
    (ha : ∀ k, Polynomial.aeval (a k) (P k) = 0) (γ : A →+* A)
    (hγ : ∀ x, γ (algebraMap B A x) = algebraMap B A (γB x)) (hγa : ∀ k, γ (a k) = a k) (x : B1 P) :
    γ (liftB1 P a ha x) = liftB1 P a ha (relationAlgebraMap P γB hinv x) := by
  have : γ.comp (liftB1 P a ha).toRingHom = (liftB1 P a ha).toRingHom.comp (relationAlgebraMap P γB hinv) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun b => ?_) (fun k => ?_))
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have e1 : (Ideal.Quotient.mk (rel P)) (MvPolynomial.C b) = algebraMap B (B1 P) b := rfl
      rw [e1, relationAlgebraMap_algebraMap, AlgHom.commutes, AlgHom.commutes, hγ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have e1 : (Ideal.Quotient.mk (rel P)) (MvPolynomial.X k) = yv P k := rfl
      rw [e1, relationAlgebraMap_generator, liftB1_apply_generator, hγa]
  exact congrArg (fun h : B1 P →+* A => h x) this

end B1
end ArtinGaloisProofs.SemilinearTraceIntegrality
