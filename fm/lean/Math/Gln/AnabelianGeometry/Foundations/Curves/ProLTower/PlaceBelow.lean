import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.AscentAlongTower
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace PlaceBelowLevel

open GenusNonIsotrivialAscent

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A] {l : ℕ}

local instance instAlgT : Algebra k (TT k A F l) := towerConstAlgebra l

local instance instTowT : IsScalarTower k F (TT k A F l) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def placeBelowTowerLevel (E : IntermediateField F (TT k A F l)) [FiniteDimensional F E]
    (W : HPlace k (E.restrictScalars k)) : HPlace k F :=
  ⟨W.1.comap (aE (k := k) E).toRingHom, fun c => by
      show aE (k := k) E (algebraMap k F c) ∈ W.1
      rw [(aE (k := k) E).commutes]
      exact W.2.1 c,
    fun htop => W.2.2 (by
      refine eq_top_iff.2 fun x _ => ?_
      have hF : ∀ y : F, aE (k := k) E y ∈ W.1 := fun y => by
        have : y ∈ W.1.comap (aE (k := k) E).toRingHom := by rw [htop]; exact ValuationSubring.mem_top y
        exact this
      have hxi : IsIntegral F ((x : TT k A F l)) :=
        IsIntegral.map (IntermediateField.val E)
          (Algebra.IsIntegral.isIntegral (R := F) (⟨x.1, x.2⟩ : E))
      let ψ : F →+* W.1 := (aE (k := k) E).toRingHom.codRestrict W.1.toSubring hF
      have hint : IsIntegral W.1 x := by
        refine ⟨(minpoly F (x : TT k A F l)).map ψ, (minpoly.monic hxi).map ψ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h1 := Polynomial.hom_eval₂ (minpoly F (x : TT k A F l))
          ((algebraMap W.1 (E.restrictScalars k)).comp ψ) (IntermediateField.val (E.restrictScalars k)).toRingHom x
        have h2 : (IntermediateField.val (E.restrictScalars k)).toRingHom.comp
            ((algebraMap W.1 (E.restrictScalars k)).comp ψ) = algebraMap F (TT k A F l) :=
          RingHom.ext fun _ => rfl
        rw [h2] at h1
        refine h1.trans ?_
        rw [← Polynomial.aeval_def]
        exact (minpoly.aeval F (x : TT k A F l)).trans rfl
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← hy]
      exact y.2)⟩

theorem placeBelowTowerLevel_eq (E : IntermediateField F (TT k A F l)) [FiniteDimensional F E]
    (W : HPlace k (E.restrictScalars k)) :
    (placeBelowTowerLevel E W).1 = W.1.comap (aE (k := k) E).toRingHom := rfl

end PlaceBelowLevel

end PadicSections.G.Mv
