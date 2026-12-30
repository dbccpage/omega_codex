import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.FunctionalCalculus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.ComplexEndomorphismFinite
open Polynomial IsLocalRing

theorem complete_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) [IsAdicComplete I S] :
    IsAdicComplete (I.map (algebraMap R S)) S := by
  have key (n : ℕ) (y : S) : y ∈ ((I.map (algebraMap R S)) ^ n • (⊤ : Submodule S S)) ↔ y ∈ (I ^ n • (⊤ : Submodule R S)) := by
    rw [Ideal.smul_top_eq_map (I := I ^ n) (S := S), Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id, Ideal.map_pow]
    simp only [Submodule.restrictScalars_mem]
  refine { haus' := fun y hy => IsHausdorff.haus' (I := I) y fun n => ?_, prec' := fun f hf => ?_ }
  · have := hy n
    rw [SModEq.zero] at this ⊢
    exact (key n y).1 this
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f fun {m n} hmn => by
      have := hf hmn
      rw [SModEq.sub_mem] at this ⊢
      exact (key m _).1 this
    refine ⟨L, fun n => ?_⟩
    have := hL n
    rw [SModEq.sub_mem] at this ⊢
    exact (key n _).2 this

theorem exists_fitting_quasi_inverse {B E : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [Ring E] [Algebra B E] [Module.Finite B E] (x : E) :
    ∃ q : B[X], aeval x q * aeval x q * x = aeval x q ∧
      ∀ y : B[X], IsUnit (1 - aeval x y * (x * (1 - aeval x q * x))) := by
  let f : B[X] →ₐ[B] E := aeval x
  let S := B[X] ⧸ RingHom.ker f
  let φ : S →ₐ[B] E := Ideal.kerLiftAlg f
  have inj : Function.Injective φ := Ideal.kerLiftAlg_injective f
  have : Module.Finite B S := Module.Finite.of_injective φ.toLinearMap inj
  let I : Ideal S := (maximalIdeal B).map (algebraMap B S)
  have : IsAdicComplete (maximalIdeal B) S := ArtinSoluble.CA.isAdicComplete_of_finite _
  have : IsAdicComplete I S := complete_map _
  have : HenselianRing S I := IsAdicComplete.henselianRing S I
  have : IsArtinianRing (S ⧸ I) := by
    let := Ideal.Quotient.field (maximalIdeal B)
    have : Module.Finite B (S ⧸ I) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ B I).toLinearMap Ideal.Quotient.mk_surjective
    have : Module.Finite (B ⧸ maximalIdeal B) (S ⧸ I) := Module.Finite.of_restrictScalars_finite B _ _
    exact IsArtinianRing.of_finite (B ⧸ maximalIdeal B) (S ⧸ I)
  obtain ⟨u, hu, hj⟩ := ArtinAllFields.OperatorCalculus.Mod.exists_drazin I (Ideal.Quotient.mk _ X)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hφ (p : B[X]) : φ (Ideal.Quotient.mk _ p) = aeval x p := rfl
  refine ⟨q, ?_, fun y => ?_⟩
  · have := congrArg φ hu
    simpa [hφ, map_mul] using this
  · have := (hj (Ideal.Quotient.mk _ y)).map φ
    simpa [hφ, map_mul, map_sub, map_one] using this

end ArtinAllFieldsProofs.ComplexEndomorphismFinite
