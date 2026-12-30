import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.WeightsCommutativeAlgebra

theorem padicInt_henselianLocalRing (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] := by
  have h : HenselianRing ℤ_[p] (IsLocalRing.maximalIdeal ℤ_[p]) := IsAdicComplete.henselianRing ℤ_[p] _
  exact ⟨fun f hf a₀ h₁ h₂ => h.is_henselian f hf a₀ h₁ (h₂.map _)⟩

theorem injective_of_ne {p : ℕ} [Fact p.Prime] (B : Type) [CommRing B] [IsDomain B] [Algebra ℤ_[p] B]
    (hp : (p : B) ≠ 0) : Function.Injective (algebraMap ℤ_[p] B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hker : (RingHom.ker (algebraMap ℤ_[p] B)).IsPrime := RingHom.ker_isPrime _
  have hne : RingHom.ker (algebraMap ℤ_[p] B) ≠ ⊥ := by
    intro h
    have hx' : x ∈ RingHom.ker (algebraMap ℤ_[p] B) := hx
    rw [h, Ideal.mem_bot] at hx'
    exact hx0 hx'
  have heq := IsLocalRing.eq_maximalIdeal (hker.isMaximal hne)
  have hpm : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.natCast_mem_maximalIdeal p
  rw [← heq, RingHom.mem_ker, map_natCast] at hpm
  exact hp hpm

theorem exists_injective_discreteValuationRing_finite_padicInt {p : ℕ} [Fact p.Prime] (B : Type) [CommRing B] [IsDomain B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B]
    (hp : (p : B) ≠ 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : CharZero O)
      (_ : Algebra ℤ_[p] O) (_ : Module.Finite ℤ_[p] O) (ψ : B →ₐ[ℤ_[p]] O), Function.Injective ψ := by
  have hinj := injective_of_ne B hp
  haveI := padicInt_henselianLocalRing p
  let M : Submonoid B := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ_[p])
  have hMle : M ≤ nonZeroDivisors B := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hx))
  let L := Localization M
  haveI : IsDomain L := IsLocalization.isDomain_localization hMle
  have hunit : ∀ y : nonZeroDivisors ℤ_[p], IsUnit (algebraMap ℤ_[p] L y) := by
    intro y
    rw [IsScalarTower.algebraMap_apply ℤ_[p] B L]
    exact IsLocalization.map_units L (⟨algebraMap ℤ_[p] B y, y, y.2, rfl⟩ : M)
  letI : Algebra ℚ_[p] L := (IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (S := ℚ_[p]) hunit).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] L :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  haveI : Module.Finite ℚ_[p] L := Module.Finite.of_isLocalization ℤ_[p] B (nonZeroDivisors ℤ_[p])
  haveI : Algebra.IsIntegral ℚ_[p] L := Algebra.IsIntegral.of_finite ℚ_[p] L
  have hfield : IsField L := isField_of_isIntegral_of_isField' (Field.toIsField ℚ_[p])
  letI : Field L := hfield.toField
  haveI : FiniteDimensional ℚ_[p] L := ‹Module.Finite ℚ_[p] L›
  haveI : Algebra.IsSeparable ℚ_[p] L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let O := integralClosure ℤ_[p] L
  haveI : IsDedekindDomain O := integralClosure.isDedekindDomain ℤ_[p] ℚ_[p] L
  haveI hfin : Module.Finite ℤ_[p] O := IsIntegralClosure.finite ℤ_[p] ℚ_[p] L O
  haveI : IsLocalRing O := FermatProofs.S_HenselianLocalRing_isLocalRing_of_isDomain_of_moduleFinite.solution (R := ℤ_[p])
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  haveI : CharZero O := ⟨fun a b h => by
    have h' := congrArg (fun x : O => (x : L)) h
    simpa using h'⟩
  have hnf : ¬ IsField O := by
    intro hf
    have hmax : (IsLocalRing.maximalIdeal O).comap (algebraMap ℤ_[p] O) = IsLocalRing.maximalIdeal ℤ_[p] :=
      IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
    have hpm : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.natCast_mem_maximalIdeal p
    rw [← hmax, Ideal.mem_comap, map_natCast, (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf,
      Ideal.mem_bot] at hpm
    exact (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)) hpm
  haveI : IsDiscreteValuationRing O := ((IsDiscreteValuationRing.TFAE O hnf).out 1 3).mpr (inferInstance : IsDedekindDomain O)
  haveI : Algebra.IsIntegral ℤ_[p] B := Algebra.IsIntegral.of_finite ℤ_[p] B
  let ψ : B →ₐ[ℤ_[p]] O := (IsScalarTower.toAlgHom ℤ_[p] B L).codRestrict O
    (fun b => (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom ℤ_[p] B L))
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfin, ψ, ?_⟩
  intro a b h
  apply IsLocalization.injective L hMle
  have h' : (IsScalarTower.toAlgHom ℤ_[p] B L) a = (IsScalarTower.toAlgHom ℤ_[p] B L) b :=
    congrArg Subtype.val h
  exact h'

end ArtinAllFieldsProofs.WeightsCommutativeAlgebra
