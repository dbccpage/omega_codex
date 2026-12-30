import Mathlib
set_option autoImplicit false
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open Module

theorem finrank_le_card {R Z : Type} [CommRing R] [IsDomain R] [CommRing Z] [IsDomain Z] [Algebra R Z]
    [Module.Finite R Z] [CharZero Z] (hinj : Function.Injective (algebraMap R Z)) (m : ℕ)
    (hm : ∀ (ι : Type) [Fintype ι] (Ω : Type) [Field Ω] (e : ι → Z →+* Ω), Function.Injective e →
      (∃ j0 : R →+* Ω, ∀ i, (e i).comp (algebraMap R Z) = j0) → (∀ i, Function.Injective (e i)) →
      Fintype.card ι ≤ m) :
    finrank R Z ≤ m := by
  classical
  have : FaithfulSMul R Z := (faithfulSMul_iff_algebraMap_injective R Z).2 hinj
  set S := Algebra.algebraMapSubmonoid Z R⁰ with hSdef
  have hS : S ≤ Z⁰ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul Z le_rfl
  let L' := Localization S
  have : IsDomain L' := IsLocalization.isDomain_localization hS
  let K := FractionRing R
  have hfin : Module.Finite K L' := inferInstance
  have : Algebra.IsIntegral K L' := Algebra.IsIntegral.of_finite K L'
  have hfield : IsField L' :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap K L').injective).1 (Field.toIsField K)
  letI : Field L' := hfield.toField
  have hZL : Function.Injective (algebraMap Z L') := IsLocalization.injective L' hS
  have : CharZero L' := charZero_of_injective_algebraMap hZL
  have : CharZero K := RingHom.charZero (algebraMap K L')
  have : FiniteDimensional K L' := hfin
  have : Algebra.IsSeparable K L' := inferInstance
  have hcard : finrank K L' = Nat.card (Field.Emb K L') := (Field.finSepDegree_eq_finrank_of_isSeparable K L').symm
  have hle1 : finrank R Z ≤ finrank K L' := by
    apply Module.finrank_le_of_rank_le
    apply rank_le
    intro s hs
    have h1 : LinearIndependent R (fun i : s => algebraMap Z L' (i : Z)) :=
      hs.map' (IsScalarTower.toAlgHom R Z L').toLinearMap
        (LinearMap.ker_eq_bot.2 hZL)
    have h2 := (LinearIndependent.iff_fractionRing R K).1 h1
    simpa using h2.fintype_card_le_finrank
  have : Finite (Field.Emb K L') := inferInstance
  letI : Fintype (Field.Emb K L') := Fintype.ofFinite _
  let Ω := AlgebraicClosure L'
  let e : Field.Emb K L' → Z →+* Ω := fun σ => (σ : L' →+* Ω).comp (algebraMap Z L')
  have he : Function.Injective e := by
    intro σ τ h
    apply AlgHom.coe_ringHom_injective
    exact IsLocalization.ringHom_ext S h
  have hj : ∃ j0 : R →+* Ω, ∀ i, (e i).comp (algebraMap R Z) = j0 := by
    refine ⟨(algebraMap K Ω).comp (algebraMap R K), fun σ => ?_⟩
    ext r
    simp only [e, RingHom.coe_comp, Function.comp_apply]
    rw [← IsScalarTower.algebraMap_apply R Z L', IsScalarTower.algebraMap_apply R K L']
    exact σ.commutes _
  have hei : ∀ i, Function.Injective (e i) := fun σ => (σ : L' →+* Ω).injective.comp hZL
  have := hm _ Ω e he hj hei
  rw [Nat.card_eq_fintype_card] at hcard
  omega

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
