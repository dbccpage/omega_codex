import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix TensorProduct
theorem nonempty_algHom_of_finiteType (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Nontrivial B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ M)
  exact ⟨(IsAlgClosed.lift : (B ⧸ M) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M)⟩
theorem exists_algHom_comp_eq_of_ker_eq {k P B B' : Type} [Field k] [IsAlgClosed k] [CommRing P] [Algebra k P] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsDomain B]
    [CommRing B'] [Algebra k B'] [Algebra.FiniteType k B'] [IsDomain B'] (φ : P →ₐ[k] B) (φ' : P →ₐ[k] B') (H : ∀ p, φ p = 0 ↔ φ' p = 0) :
    ∃ (ψ : B →ₐ[k] k) (ψ' : B' →ₐ[k] k), ∀ p, ψ (φ p) = ψ' (φ' p) := by
  let I : Ideal P := RingHom.ker φ
  let f : (P ⧸ I) →ₐ[k] B := Ideal.Quotient.liftₐ I φ fun a ha => ha
  let f' : (P ⧸ I) →ₐ[k] B' := Ideal.Quotient.liftₐ I φ' fun a ha => (H a).1 ha
  let := f.toRingHom.toAlgebra
  let := f'.toRingHom.toAlgebra
  have : IsScalarTower k (P ⧸ I) B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : IsScalarTower k (P ⧸ I) B' := IsScalarTower.of_algebraMap_eq fun c => (f'.commutes c).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (P ⧸ I) B B' (by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha) (by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((H a).2 ha))
  have : Algebra.FiniteType (P ⧸ I) B' := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.FiniteType k (B ⊗[P ⧸ I] B') := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  obtain ⟨χ⟩ := nonempty_algHom_of_finiteType k (B ⊗[P ⧸ I] B')
  refine ⟨χ.comp Algebra.TensorProduct.includeLeft, χ.comp ((Algebra.TensorProduct.includeRight (R := P ⧸ I) (A := B)).restrictScalars k), fun p => ?_⟩
  refine congrArg χ ?_
  change (algebraMap (P ⧸ I) B (Ideal.Quotient.mk I p)) ⊗ₜ[P ⧸ I] (1 : B') = (1 : B) ⊗ₜ[P ⧸ I] (algebraMap (P ⧸ I) B' (Ideal.Quotient.mk I p))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
theorem orb_pt {k P B B' : Type} [Field k] [IsAlgClosed k] [CommRing P] [Algebra k P] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsDomain B]
    [CommRing B'] [Algebra k B'] [Algebra.FiniteType k B'] [IsDomain B'] (φ : P →ₐ[k] B) (φ' : P →ₐ[k] B') (H : ∀ p, φ p = 0 ↔ φ' p = 0) {b : B} {b' : B'} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ (ψ : B →ₐ[k] k) (ψ' : B' →ₐ[k] k), ψ b ≠ 0 ∧ ψ' b' ≠ 0 ∧ ∀ p, ψ (φ p) = ψ' (φ' p) := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  have l' := powers_le_nonZeroDivisors_of_noZeroDivisors hb'
  have : IsDomain (Localization.Away b) := IsLocalization.isDomain_localization l
  have : IsDomain (Localization.Away b') := IsLocalization.isDomain_localization l'
  have : Algebra.FiniteType k (Localization.Away b) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType k (Localization.Away b') := Algebra.FiniteType.trans (S := B') inferInstance inferInstance
  obtain ⟨ψ, ψ', hψ⟩ := exists_algHom_comp_eq_of_ker_eq ((IsScalarTower.toAlgHom k B (Localization.Away b)).comp φ) ((IsScalarTower.toAlgHom k B' (Localization.Away b')).comp φ') fun p => by
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_eq_zero_iff _ (IsLocalization.injective (Localization.Away b) l),
      map_eq_zero_iff _ (IsLocalization.injective (Localization.Away b') l'), H]
  exact ⟨ψ.comp (IsScalarTower.toAlgHom k B _), ψ'.comp (IsScalarTower.toAlgHom k B' _),
    ((IsLocalization.Away.algebraMap_isUnit b).map ψ).ne_zero, ((IsLocalization.Away.algebraMap_isUnit b').map ψ').ne_zero, hψ⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
