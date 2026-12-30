import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.Graph
import Gln.AlgebraicGeometry.Resolution.Descent.GraphStandardSmooth

universe u

namespace Hironaka

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem smooth_specMap_algebraMap_graphAway [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphAway f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (GraphAway f v) :=
    isStandardSmooth_graphAway f v hv
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (GraphAway f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (GraphAway f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (GraphAway f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem smoothOfRelativeDimension_specMap_algebraMap_graphAway [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphAway f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelativeDimension_algebraMap_graphAway f v hv n hn)

theorem isOpenImmersion_specMap_algebraMap_graphAway
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (GraphAlgebra f) (GraphAway f v)))) := by
  have : IsLocalization.Away (graphMinorDet f v) (GraphAway f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (graphMinorDet f v) ..

instance instIsOpenImmersionSpecMapGraphAway
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (GraphAlgebra f) (GraphAway f v)))) :=
  isOpenImmersion_specMap_algebraMap_graphAway f v

theorem range_specMap_algebraMap_graphAway
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (GraphAlgebra f) (GraphAway f v)))).base =
      (PrimeSpectrum.basicOpen (graphMinorDet f v) : Set (PrimeSpectrum (GraphAlgebra f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := GraphAlgebra f)
    (GraphAway f v) (graphMinorDet f v)
  exact h

theorem opensRange_specMap_algebraMap_graphAway
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (GraphAlgebra f) (GraphAway f v)))).opensRange =
      PrimeSpectrum.basicOpen (graphMinorDet f v) := by
  apply TopologicalSpace.Opens.ext
  exact range_specMap_algebraMap_graphAway f v

theorem algebraMap_graphAway_eq_comp
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (GraphAway f v)) =
      (algebraMap (GraphAlgebra f) (GraphAway f v)).comp
        (algebraMap (MvPolynomial τ R) (GraphAlgebra f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (GraphAlgebra f) (GraphAway f v)

theorem specMap_algebraMap_graphAway_eq_comp
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphAway f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (GraphAlgebra f) (GraphAway f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphAlgebra f))) := by
  rw [algebraMap_graphAway_eq_comp f v, CommRingCat.ofHom_comp, Spec.map_comp]

end Hironaka
