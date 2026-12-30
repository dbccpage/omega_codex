import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem hilbertianOfTiedRange_of_hilbertianOfTied (tie : HilbertianFields.HilbertianOfTied) (iso : HilbertianFields.HilbertianOfRingEquiv) : HilbertianFields.HilbertianOfTiedRange := by
  intro K M E _ _ _ _ _ _ _ _ hK ht
  let φ : M →ₐ[K] E := IsScalarTower.toAlgHom K M E
  have e : M ≃+* φ.fieldRange := (AlgEquiv.ofInjectiveField φ).toRingEquiv
  exact iso _ _ ⟨e.symm⟩ (tie K E φ.fieldRange hK ht)

end HilbertianFields.HilbertianProofs
