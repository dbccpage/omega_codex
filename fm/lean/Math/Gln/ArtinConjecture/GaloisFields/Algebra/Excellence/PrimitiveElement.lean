import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open Polynomial IntermediateField

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem exists_separable_primitive_element {S T : Type} [CommRing S] [IsDomain S] [CharZero S] [CommRing T] [IsDomain T]
    [IsIntegrallyClosed T] [Algebra S T] [Module.Finite S T] (hinj : Function.Injective (algebraMap S T)) :
    ∃ (t0 : T) (f0 : S[X]), aeval t0 f0 = 0 ∧ aeval t0 (derivative f0) ≠ 0 ∧
      ∀ u : T, ∃ s : S, s ≠ 0 ∧ ∃ g : S[X], algebraMap S T s * u = aeval t0 g := by
  classical
  haveI : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2 hinj
  haveI : Module.IsTorsionFree S T := inferInstance
  haveI : IsIntegralClosure T S (FractionRing T) := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : Algebra.IsAlgebraic (FractionRing S) (FractionRing T) := isAlgebraic_of_isFractionRing S T ..
  haveI : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors S)) (FractionRing T) :=
    IsIntegralClosure.isLocalization _ (FractionRing S) _ _
  haveI : FiniteDimensional (FractionRing S) (FractionRing T) := .of_isLocalization S T (nonZeroDivisors S)
  haveI : CharZero (FractionRing S) := charZero_of_injective_algebraMap (IsFractionRing.injective S _)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing S) (FractionRing T)
  obtain ⟨⟨t0, ⟨_, s, hs, rfl⟩⟩, hαe⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid T (nonZeroDivisors S)) α
  have hc : algebraMap T (FractionRing T) (algebraMap S T s) =
      algebraMap (FractionRing S) (FractionRing T) (algebraMap S (FractionRing S) s) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hc0 : algebraMap (FractionRing S) (FractionRing T) (algebraMap S (FractionRing S) s) ≠ 0 := by
    rw [← hc]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hs)))
  have hx : algebraMap T (FractionRing T) t0 =
      α * algebraMap (FractionRing S) (FractionRing T) (algebraMap S (FractionRing S) s) := by
    rw [← hαe, ← hc]
    exact (IsLocalization.mk'_spec _ _ _).symm
  have htop : (FractionRing S)⟮algebraMap T (FractionRing T) t0⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, adjoin_simple_le_iff]
    have : α = algebraMap T (FractionRing T) t0 /
        algebraMap (FractionRing S) (FractionRing T) (algebraMap S (FractionRing S) s) := by
      rw [hx, mul_div_cancel_right₀ _ hc0]
    rw [this]
    exact div_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)
  have hxint : IsIntegral (FractionRing S) (algebraMap T (FractionRing T) t0) := Algebra.IsIntegral.isIntegral _
  have hadj : Algebra.adjoin (FractionRing S) {algebraMap T (FractionRing T) t0} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic, htop, IntermediateField.top_toSubalgebra]
  have hsm : ∀ (c : S) (p : (FractionRing S)[X]) (z : FractionRing T),
      aeval z (c • p) = algebraMap S (FractionRing T) c * aeval z p := by
    intro c p z
    rw [← algebraMap_smul (FractionRing S) c p, smul_eq_C_mul, map_mul, aeval_C, ← IsScalarTower.algebraMap_apply]
  have hrep : ∀ p : (FractionRing S)[X], ∃ b : S, b ≠ 0 ∧ ∃ g : S[X],
      aeval (algebraMap T (FractionRing T) t0) g =
        algebraMap S (FractionRing T) b * aeval (algebraMap T (FractionRing T) t0) p ∧
      g.map (algebraMap S (FractionRing S)) = b • p := by
    intro p
    obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors S) p
    refine ⟨b, nonZeroDivisors.ne_zero hbm, _, ?_, hb⟩
    rw [← aeval_map_algebraMap (FractionRing S), hb, hsm]
  obtain ⟨b, hb0, f0, hf0, hf0m⟩ := hrep (minpoly (FractionRing S) (algebraMap T (FractionRing T) t0))
  refine ⟨t0, f0, ?_, ?_, ?_⟩
  · apply IsFractionRing.injective T (FractionRing T)
    rw [← Polynomial.aeval_algebraMap_apply, hf0, minpoly.aeval, mul_zero, map_zero]
  · intro h0
    have h1 := congrArg (algebraMap T (FractionRing T)) h0
    rw [← Polynomial.aeval_algebraMap_apply, map_zero, ← aeval_map_algebraMap (FractionRing S),
      ← derivative_map, hf0m, derivative_smul, hsm] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · rw [IsScalarTower.algebraMap_apply S T (FractionRing T)] at h
      exact hb0 ((map_eq_zero_iff _ hinj).1 ((map_eq_zero_iff _ (IsFractionRing.injective T (FractionRing T))).1 h))
    · exact (Algebra.IsSeparable.isSeparable (FractionRing S) _).aeval_derivative_ne_zero (minpoly.aeval _ _) h
  · intro u
    have hu : algebraMap T (FractionRing T) u ∈ Algebra.adjoin (FractionRing S) {algebraMap T (FractionRing T) t0} := by
      rw [hadj]; exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
    obtain ⟨p, hp⟩ := hu
    obtain ⟨c, hc0', g, hg, -⟩ := hrep p
    refine ⟨c, hc0', g, ?_⟩
    apply IsFractionRing.injective T (FractionRing T)
    rw [← Polynomial.aeval_algebraMap_apply, hg, map_mul, ← IsScalarTower.algebraMap_apply]
    exact congrArg _ hp.symm
end ArtinGaloisProofs.ConductorAdjoinRoot
