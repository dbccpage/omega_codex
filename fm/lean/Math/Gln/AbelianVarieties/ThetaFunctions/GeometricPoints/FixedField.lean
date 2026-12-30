import Gln.AbelianVarieties.ThetaFunctions.Places.ConjugatePrimes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialLatticeStatement

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry NumberField Five
variable {K F M : Fld}

theorem ptMap_mor {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AbVar K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : AdditiveValuedPoints A i) :
    (AdditiveValuedPoints.map A ψ h P).mor = specMap ψ ≫ P.mor := rfl

theorem ptMap_injective {K R R' : Type} [Field K] [Field R] [Field R'] (A : AbVar K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (AdditiveValuedPoints.map A ψ h) := by
  intro P Q e
  have : Flat (specMap ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap ψ)
  exact AdditiveValuedPoints.ext ((cancel_epi (specMap ψ)).mp (congrArg AdditiveValuedPoints.mor e))

theorem exists_of_torsion (h : TorsionCount) {A : AbVar K} {σ : K →+* ℂ} {e : Qb →+* ℂ}
    (he : e.comp (algebraMap K Qb) = σ) {n : ℕ} (hn : n ≠ 0) {P : AdditiveValuedPoints A σ} (hP : n • P = 0) :
    ∃ Q : Geo A, AdditiveValuedPoints.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := Geo A) n).ker → (nsmulAddMonoidHom (α := AdditiveValuedPoints A σ) n).ker :=
    fun Q => ⟨AdditiveValuedPoints.map A e he Q.1, by
      show n • AdditiveValuedPoints.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A Qb (algebraMap K Qb) n hn
  have : Finite (nsmulAddMonoidHom (α := AdditiveValuedPoints A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (ptMap_injective A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem exists_emb : Nonempty (Qb →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)⟩

theorem mem_of_fixed [NumberField K] {z : Qb} (h : ∀ g : Gal K, g.1 z = z) : z ∈ K := by
  have := C2.galois K
  have h1 : z ∈ (⊥ : IntermediateField K Qb) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : AbVar K} {B : AbVar F} {C : AbVar M} {a : Chart A} {b : Chart B} {c : Chart C}
end ThetaGeometricPoints
