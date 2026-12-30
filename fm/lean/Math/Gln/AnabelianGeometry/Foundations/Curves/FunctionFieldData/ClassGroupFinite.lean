import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial

theorem finite_classGroup_integralClosure_adjoin {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] (t : K)
    (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K] :
    Finite (ClassGroup (integralClosure (Algebra.adjoin k {t}) K)) := by
  classical
  let A := Algebra.adjoin k {t}
  let e : k[X] ≃+* A := (Polynomial.algEquivOfTranscendental k t ht).toRingEquiv
  let O := integralClosure A K
  let i1 : Algebra k[X] k⟮t⟯ := ((algebraMap A k⟮t⟯).comp e.symm.symm.toRingHom).toAlgebra
  have : IsFractionRing k[X] k⟮t⟯ := (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := k⟮t⟯) (h := e.symm)).1 inferInstance
  let i2 : Algebra k[X] K := ((algebraMap A K).comp e.toRingHom).toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i3 : Algebra k[X] O := ((algebraMap A O).comp e.toRingHom).toAlgebra
  have : IsScalarTower k[X] O K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i4 : Algebra k[X] A := e.toRingHom.toAlgebra
  have : IsScalarTower k[X] A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral k[X] A :=
    Algebra.isIntegral_of_surjective e.surjective
  have : IsIntegralClosure O k[X] K := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · exact ⟨⟨x, hx.tower_top⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact isIntegral_trans (R := k[X]) (A := A) _ y.2
  have := ClassGroup.fintypeOfAdmissibleOfFinite (R := k[X]) (S := O) k⟮t⟯ K
    Polynomial.cardPowDegreeIsAdmissible
  exact Finite.of_fintype _

end Hzk
end G
end PadicSections
