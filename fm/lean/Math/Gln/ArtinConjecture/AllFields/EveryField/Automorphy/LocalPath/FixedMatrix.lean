import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointDatum.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.FixedMatrix
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability ArtinAllFieldsProofs.PointDatumIntegralLift
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem famMat_mem (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E))) (T : Subring (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b, t i a b ∈ T) (hξ : ∀ τ, Polynomial.C (X.ξ τ) ∈ T) (i j : Fin n) :
    (tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2) i j ∈ T :=
  Mv.tup_mem_submonoid (Mv.entM n T) (fun k a b => ht k a b) (fun _ => Mv.Dm_mem_entM_of_mem _ (hξ _) _) i j

theorem galoisAction_eval_eq_eval_map {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A) (g : Γ p)
    (f : Polynomial (IntegersTensorAinf E)) :
    (mσ A g).R (Mv.evX o s f) = Mv.evX o s (f.map (coeffTensorMap (OE E) (σA g)).toRingHom) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := (mσ A g).R.comp (Mv.evX o s))
    (g := (Mv.evX o s).comp (Polynomial.mapRingHom (coeffTensorMap (OE E) (σA g)).toRingHom))
    (fun a => by simp [Mv.evalAtCoeff_C, galois_tensorMap]) (by simp [Mv.evalAtCoeff_X, Mor.morphism_map_coeff, mσ])) f

theorem famMat_fix (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) (s : A) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) (hu : σF g X.u = X.u) :
    ((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s)).map (mσ A g).R =
      (tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s) := by
  have mem := famMat_mem X st t
    (RingHom.eqLocus (Polynomial.mapRingHom (coeffTensorMap (OE E) (σA g)).toRingHom) (RingHom.id _))
    (fun i a b => by
      show Polynomial.map _ _ = _
      ext k
      rw [Polynomial.coeff_map]
      exact X.fixes_series_ring g hg hu _ (ht i a b k))
    (fun τ => by
      show Polynomial.map _ _ = _
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C (X.fix g hg hu τ))
  ext i j
  simp only [Matrix.map_apply]
  rw [galoisAction_eval_eq_eval_map]
  exact congrArg (Mv.evX o s) (mem i j)
end
section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem pi_eval_eq_eval_map {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A)
    (f : Polynomial (IntegersTensorAinf E)) :
    (mπ p A).R (Mv.evX o s f) = Mv.evX o s (f.map (coeffTensorMap (OE E) (piA p)).toRingHom) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := (mπ p A).R.comp (Mv.evX o s))
    (g := (Mv.evX o s).comp (Polynomial.mapRingHom (coeffTensorMap (OE E) (piA p)).toRingHom))
    (fun a => by simp [Mv.evalAtCoeff_C, constantTerm_tensorMap]) (by rw [O.mπ_eq A]; simp [Mv.evalAtCoeff_X, Mor.morphism_map_coeff])) f

theorem galois_fixes_frobenius_pi_familyMatrix (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) (s : A) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) :
    (((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s)).map
        ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))).map (mσ A g).B =
      ((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s)).map
        ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) := by
  have mem := famMat_mem X st t
    (RingHom.eqLocus (Polynomial.mapRingHom ((coeffTensorMap (OE E) (σA g)).comp (coeffTensorMap (OE E) (piA p))).toRingHom)
      (Polynomial.mapRingHom (coeffTensorMap (OE E) (piA p)).toRingHom))
    (fun i a b => by
      show Polynomial.map _ _ = Polynomial.map _ _
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact breuilKisinCoeffSubmodule_le_fixπ X.u1 hg (ht i a b k))
    (fun τ => by
      show Polynomial.map _ _ = Polynomial.map _ _
      rw [Polynomial.map_C, Polynomial.map_C]
      exact congrArg Polynomial.C (breuilKisinCoeffSubmodule_le_fixπ X.u1 hg (X.ξS τ)))
  ext i j
  simp only [Matrix.map_apply, RingHom.comp_apply]
  rw [Mor.morphism_map_toBmax, σR_φR, pi_eval_eq_eval_map, galoisAction_eval_eq_eval_map, Polynomial.map_map]
  exact congrArg (fun y => rB p A ((mφ p A).R (Mv.evX o s y))) (mem i j)
end
section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem familyMatrix_entry_mem_nicePolynomials (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (i j : Fin n) :
    (tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2) i j ∈ Mv.NicePolynomialSubring E :=
  famMat_mem X st t (Mv.NicePolynomialSubring E)
    (fun i a b => by
      rw [(t i a b).as_sum_range_C_mul_X_pow]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (Mv.C_mem_nicePolynomialSubring (breuilKisinCoeffSubmodule_nice X.u1 (ht i a b k)))
        (Subring.pow_mem _ Mv.X_mem_nicePolynomialSubring _))
    (fun τ => Mv.C_mem_nicePolynomialSubring (breuilKisinCoeffSubmodule_nice X.u1 (X.ξS τ))) i j

theorem niceR_eval_familyMatrix_entry (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) (s : A) (i j : Fin n) :
    IsNiceWithCoefficients (((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s)) i j) :=
  Mv.isNiceWithCoefficients_evalAtCoeff o s (coeffAinfFacts_holds p) (familyMatrix_entry_mem_nicePolynomials X st t ht i j)
end
end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.FixedMatrix
