import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
set_option autoImplicit false
open Polynomial

theorem ArtinGalois.Fam.coprimeFactorizationEtaleLift_holds : ArtinGalois.Fam.CoprimeFactorizationEtaleLift := by
  unfold ArtinGalois.Fam.CoprimeFactorizationEtaleLift
  intro A _ 𝔯 _ P Q1 Q2 hP hQ1 hQ2 hcop hmap
  obtain ⟨A', _, _, _, Q, _, _, f', g', hbij, hf', hg', hfac, hcop', h1, h2⟩ :=
    Algebra.exists_etale_bijective_residueFieldMap_and_map_eq_mul_and_isCoprime 𝔯 P Q1 Q2
      hP hQ1 hQ2 hmap hcop
  let φ := (Ideal.ResidueField.mapₐ 𝔯 Q (Algebra.ofId A A') (Ideal.over_def Q 𝔯))
  let e : 𝔯.ResidueField ≃+* Q.ResidueField := RingEquiv.ofBijective φ.toRingHom hbij
  have he : ∀ x, e x = φ x := fun x => rfl
  have hs : ∀ x : A, e.symm (algebraMap A Q.ResidueField x) = algebraMap A 𝔯.ResidueField x := by
    intro x
    rw [RingEquiv.symm_apply_eq, he, AlgHom.commutes]
  let ρ : A' →+* 𝔯.ResidueField := e.symm.toRingHom.comp (algebraMap A' Q.ResidueField)
  refine ⟨A', inferInstance, inferInstance, inferInstance, ρ, ?_, f', g', hf', hg', hcop', hfac, ?_, ?_⟩
  · ext a
    simp only [ρ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← IsScalarTower.algebraMap_apply, hs]
  · have : f'.map ρ = (f'.map (algebraMap A' Q.ResidueField)).map e.symm.toRingHom := by
      rw [Polynomial.map_map]
    rw [this, ← h1, Polynomial.map_map]
    convert Polynomial.map_id
    exact RingHom.ext fun y => e.symm_apply_apply y
  · have : g'.map ρ = (g'.map (algebraMap A' Q.ResidueField)).map e.symm.toRingHom := by
      rw [Polynomial.map_map]
    rw [this, ← h2, Polynomial.map_map]
    convert Polynomial.map_id
    exact RingHom.ext fun y => e.symm_apply_apply y
