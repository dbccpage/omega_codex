import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.OneVariableReduction
open Polynomial

theorem exists_ringEquiv_mvPolynomial_fin_one (K : Type) [Field K] : ∃ e : K[X] ≃+* MvPolynomial (Fin 1) K, ∀ a : Fin 1 → K,
    (MvPolynomial.eval a).comp (e : K[X] →+* MvPolynomial (Fin 1) K) = evalRingHom (a 0) := by
  let φ : K[X] →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
  let ψ : MvPolynomial (Fin 1) K →ₐ[K] K[X] := MvPolynomial.aeval (fun _ => X)
  have h1 : φ.comp ψ = AlgHom.id _ _ := MvPolynomial.algHom_ext fun i => by
    have h : i = 0 := Subsingleton.elim _ _
    subst h
    simp [φ, ψ]
  have h2 : ψ.comp φ = AlgHom.id _ _ := Polynomial.algHom_ext (by simp [φ, ψ])
  refine ⟨(AlgEquiv.ofAlgHom φ ψ h1 h2).toRingEquiv, fun a => ?_⟩
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · change MvPolynomial.eval a (φ (C c)) = eval (a 0) (C c)
    simp [φ]
  · change MvPolynomial.eval a (φ X) = eval (a 0) X
    simp [φ]

theorem irreducible_and_separable_map_ringEquiv {A R F L : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field L] [Algebra R L] [IsFractionRing R L]
    (e : A ≃+* R) (f : A[X]) (hm : f.Monic) (hi : Irreducible f)
    (hs : (f.map (algebraMap A F)).Separable) :
    Irreducible ((f.map (e : A →+* R)).map (algebraMap R L)) ∧
      ((f.map (e : A →+* R)).map (algebraMap R L)).Separable := by
  have hirr : Irreducible (f.map (e : A →+* R)) := by
    have h := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 hi
    rwa [Polynomial.mapEquiv_apply] at h
  have hinj : Function.Injective ((algebraMap R L).comp (e : A →+* R)) :=
    (IsFractionRing.injective R L).comp e.injective
  refine ⟨((hm.map _).irreducible_iff_irreducible_map_fraction_map).1 hirr, ?_⟩
  have h3 := hs.map (f := (IsFractionRing.lift hinj : F →+* L))
  have h4 : (IsFractionRing.lift hinj : F →+* L).comp (algebraMap A F) =
      (algebraMap R L).comp (e : A →+* R) :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap hinj x
  rw [Polynomial.map_map] at h3 ⊢
  rwa [h4] at h3

end HilbertianFields.HilbertianProofs.OneVariableReduction

open Polynomial in
theorem HilbertianFields.HilbertianProofs.one_variable_of_hilbertian : HilbertianFields.OneVariableOfHilbertian := by
  intro K _ hK f hm hi hs hfin
  obtain ⟨e, he⟩ := HilbertianFields.HilbertianProofs.OneVariableReduction.exists_ringEquiv_mvPolynomial_fin_one K
  obtain ⟨S, hS⟩ := hfin.exists_finset
  have hq : (∏ s ∈ S, (X - C s) : K[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => X_sub_C_ne_zero s
  have hz : ∀ x ∈ S, evalRingHom x (∏ s ∈ S, (X - C s) : K[X]) = 0 := by
    intro x hx
    rw [map_prod]
    exact Finset.prod_eq_zero hx (by simp)
  generalize (∏ s ∈ S, (X - C s) : K[X]) = q at hq hz
  have hq' : (e : K[X] →+* MvPolynomial (Fin 1) K) q ≠ 0 :=
    (map_ne_zero_iff _ e.injective).2 hq
  have hmv := HilbertianFields.HilbertianProofs.OneVariableReduction.irreducible_and_separable_map_ringEquiv (L := FractionRing (MvPolynomial (Fin 1) K)) e f hm hi hs
  generalize (e : K[X] →+* MvPolynomial (Fin 1) K) = φ at he hq' hmv
  obtain ⟨a, ha, hf⟩ := hK 1 {f.map φ} (φ q) hq' (by
      intro f' hf'
      rw [Finset.mem_singleton] at hf'
      rw [hf']
      exact hmv)
  have h4 := hf _ (Finset.mem_singleton_self _)
  rw [Polynomial.map_map, he] at h4
  apply ha
  rw [← RingHom.comp_apply, he]
  exact hz _ ((hS _).2 h4)
