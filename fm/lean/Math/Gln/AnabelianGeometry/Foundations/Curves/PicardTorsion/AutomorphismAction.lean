import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TransitivityOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.InvariantDivisorClasses
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

noncomputable section

namespace PadicSections
namespace G
namespace PicardDescentAutomorphisms

open B UltralimitFunctionField

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def constantFieldAut (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) : ConstantPreservingAut₃ KK F :=
  ⟨σ.toRingEquiv, fun c => by
      have h : σ (algebraMap KK F c) ∈ Set.range (algebraMap KK F) := by
        rw [← show Set.range (fun c : KK => σ (algebraMap KK F c)) = Set.range (algebraMap KK F)
          from hσ]
        exact ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := h
      exact ⟨c', hc'.symm⟩,
    fun c => by
      obtain ⟨c', hc'⟩ := exists_symm_algebraMap_eq_of_mem_gg hσ c
      exact ⟨c', hc'⟩⟩

theorem push_eq (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) :
    HPlace.push (constantFieldAut σ hσ) V = galoisActPlace σ hσ V := Subtype.ext rfl

theorem mapDomain_galoisActPlace_mem_prin (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) {D : HDiv KK F} (hD : D ∈ Prin KK F) :
    D.mapDomain (galoisActPlace σ hσ) ∈ Prin KK F := by
  have h := push_mem_Prin (constantFieldAut σ hσ) hD
  have e : (galoisActPlace σ hσ) = HPlace.push (constantFieldAut σ hσ) := funext fun V => (push_eq σ hσ V).symm
  rw [e]
  exact h

omit [Algebra k1 KK] [Algebra k1 F] [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F] in
theorem over_act (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) {x : HPlace k1 F1} {V : HPlace KK F}
    (h : Over x V) : Over x (galoisActPlace σ hσ V) := by
  unfold Over at *
  rw [← h]
  ext a
  simp only [ValuationSubring.mem_comap]
  show (σ.symm : F →+* F) (algebraMap F1 F a) ∈ V.1 ↔ algebraMap F1 F a ∈ V.1
  rw [show (σ.symm : F →+* F) (algebraMap F1 F a) = σ.symm (algebraMap F1 F a) from rfl,
    AlgEquiv.commutes]

end PicardDescentAutomorphisms
end G
end PadicSections
