import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.InertiaGroups
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.FiniteImage

namespace PadicSections
namespace G
open Matrix

theorem coe_generalLinearGroup_map_fin_two {E K : Type} [Field E] [Field K] (f : E →+* K)
    (A : Matrix.GeneralLinearGroup (Fin 2) E) :
    ((Matrix.GeneralLinearGroup.map f A : Matrix.GeneralLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = (A : Matrix (Fin 2) (Fin 2) E).map f := rfl

theorem generalLinearGroup_map_injective_of_field {E K : Type} [Field E] [Field K] (f : E →+* K) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) f) := by
  intro A B h
  apply Units.ext
  have h' := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => (u : Matrix (Fin 2) (Fin 2) K)) h
  simp only [coe_generalLinearGroup_map_fin_two] at h'
  ext i j
  exact f.injective (congrFun (congrFun h' i) j)

theorem map_ne_scalar_of_ne_scalar {E K : Type} [Field E] [Field K] (f : E →+* K)
    (A : Matrix (Fin 2) (Fin 2) E) (hA : ∀ c : E, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) E)) :
    ∀ c : K, A.map f ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro c h
  apply hA (A 0 0)
  have e := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [Matrix.one_apply] at e00 e01 e10 e11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · exact e01
  · exact e10
  · exact f.injective (e11.trans e00.symm)

theorem finiteInertiaImage_nonscalar_case (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (F : Type) [Field F] [Finite F]
    [CharP F p] (E : Type) [Field E] [Algebra ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E) (hT : TameRelationAtInfinity)
    (w : ValuationSubring (HE.Cl (RatFunc F))) (hw : w ≠ ⊤) (hwi : 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)))
    (hfin : (V '' {g | IsWildInertia g w}).Finite)
    (hns : ∃ π, IsWildInertia π w ∧ ∀ c : E, (V π : Matrix (Fin 2) (Fin 2) E) ≠ c • 1) :
    (V '' {g | HE.InertAt g w}).Finite := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  haveI : CharZero (AlgebraicClosure E) :=
    charZero_of_injective_algebraMap (algebraMap E (AlgebraicClosure E)).injective
  set f := algebraMap E (AlgebraicClosure E)
  set Vb := (Matrix.GeneralLinearGroup.map (n := Fin 2) f).comp V
  obtain ⟨ph, -, hrel⟩ := hT p hp F w hw hwi
  have hQ : 2 ≤ Nat.card F := Finite.one_lt_card
  have hb := finite_inertia_image_of_tame_relation Vb (inertiaSubgroupAt w) (wildInertiaSubgroupAt w) (fun g hg π hπ => conj_mem_wildInertiaSubgroupAt w g hg π hπ)
    (by
      have : Vb '' (wildInertiaSubgroupAt w : Set _) = Matrix.GeneralLinearGroup.map f '' (V '' {g | IsWildInertia g w}) := by
        rw [Set.image_image]; rfl
      rw [this]; exact hfin.image _)
    (by
      obtain ⟨π, hπ, hc⟩ := hns
      exact ⟨π, hπ, map_ne_scalar_of_ne_scalar f _ hc⟩)
    ph (Nat.card F) hQ (fun g hg => hrel g hg)
  have : Vb '' (inertiaSubgroupAt w : Set _) = Matrix.GeneralLinearGroup.map f '' (V '' {g | HE.InertAt g w}) := by
    rw [Set.image_image]; rfl
  rw [this] at hb
  exact hb.of_finite_image (generalLinearGroup_map_injective_of_field f).injOn

end G
end PadicSections
