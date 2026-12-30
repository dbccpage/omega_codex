import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CommutingStableLattice

open TensorProduct

theorem exists_common (Λ Ω : Type) [CommRing Λ] [IsDomain Λ] [Field Ω] (x : Λ →+* Ω) :
    ∃ (V : ValuationSubring (FractionRing Λ)) (hV : ∀ a, algebraMap Λ (FractionRing Λ) a ∈ V)
      (L : Type) (_ : Field L) (ι : Ω →+* L) (ρ : V →+* L),
      ∀ a, ρ ⟨algebraMap Λ (FractionRing Λ) a, hV a⟩ = ι (x a) := by
  classical
  set K := FractionRing Λ
  set p := RingHom.ker x
  haveI : p.IsPrime := RingHom.ker_isPrime x
  let R := Localization.AtPrime p
  have hunit : ∀ y : p.primeCompl, IsUnit (algebraMap Λ K y) := by
    intro y
    refine IsUnit.mk0 _ ?_
    intro h
    rw [IsFractionRing.to_map_eq_zero_iff] at h
    exact y.2 (h ▸ p.zero_mem)
  let f : R →+* K := IsLocalization.lift (M := p.primeCompl) (S := R) hunit
  have hf : ∀ a, f (algebraMap Λ R a) = algebraMap Λ K a := fun a => IsLocalization.lift_eq hunit a
  obtain ⟨V, hfV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hV : ∀ a, algebraMap Λ K a ∈ V := fun a => hf a ▸ hfV (algebraMap Λ R a)
  let φV : Λ →+* V :=
    { toFun := fun a => ⟨algebraMap Λ K a, hV a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let r : V →+* IsLocalRing.ResidueField V := IsLocalRing.residue V
  have hker : ∀ a, r (φV a) = 0 ↔ a ∈ p := by
    intro a
    have hg : (f.codRestrict V.toSubring hfV) (algebraMap Λ R a) = φV a := Subtype.ext (hf a)
    constructor
    · intro h
      by_contra ha
      have hu : IsUnit (algebraMap Λ R a) := IsLocalization.map_units R (⟨a, ha⟩ : p.primeCompl)
      have hu2 : IsUnit (φV a) := by
        have := hu.map (f.codRestrict V.toSubring hfV)
        rw [hg] at this
        exact this
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu2 h
    · intro ha
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rw [← hg] at hu
      have hu3 := IsUnit.of_map (f.codRestrict V.toSubring hfV) _ hu
      have hm : algebraMap Λ R a ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff R p a).mpr ha
      exact (IsLocalRing.mem_maximalIdeal _).mp hm hu3
  let R0 := Λ ⧸ p
  let x0 : R0 →+* Ω := RingHom.kerLift x
  have hx0 : Function.Injective x0 := RingHom.kerLift_injective x
  let y0 : R0 →+* IsLocalRing.ResidueField V :=
    Ideal.Quotient.lift p (r.comp φV) (fun a ha => (hker a).mpr ha)
  have hy0 : Function.Injective y0 := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hker a).mp hz
  letI : Algebra R0 Ω := x0.toAlgebra
  letI : Algebra R0 (IsLocalRing.ResidueField V) := y0.toAlgebra
  haveI : Nontrivial (Ω ⊗[R0] IsLocalRing.ResidueField V) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R0 Ω _ hx0 hy0
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Ω ⊗[R0] IsLocalRing.ResidueField V)
  let q := Ideal.Quotient.mk m
  let ι : Ω →+* _ := q.comp (Algebra.TensorProduct.includeLeft : Ω →ₐ[R0] Ω ⊗[R0] _).toRingHom
  let ρ : V →+* _ := q.comp ((Algebra.TensorProduct.includeRight : _ →ₐ[R0] Ω ⊗[R0] _).toRingHom.comp r)
  refine ⟨V, hV, _ ⧸ m, Ideal.Quotient.field m, ι, ρ, fun a => ?_⟩
  have e1 : x a = algebraMap R0 Ω (Ideal.Quotient.mk p a) := rfl
  have e2 : r ⟨algebraMap Λ K a, hV a⟩ = algebraMap R0 _ (Ideal.Quotient.mk p a) := rfl
  simp only [ι, ρ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [e1, e2, AlgHom.commutes, AlgHom.commutes]

end ArtinGaloisProofs.CommutingStableLattice
