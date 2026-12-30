import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.PlacesAbove

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H IsDedekindDomain
open scoped Pointwise

def valuationDecompositionGroup {F' F : Type} [Field F'] [Field F] [Algebra F' F] (W : ValuationSubring F) :
    Subgroup (F ≃ₐ[F'] F) where
  carrier := {σ | ∀ a, σ a ∈ W ↔ a ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hσ (τ a)).trans (hτ a)
  inv_mem' := fun {σ} hσ a => by
    have := hσ (σ⁻¹ a)
    rw [show σ (σ⁻¹ a) = a from AlgEquiv.apply_symm_apply σ a] at this
    exact this.symm

theorem valuation_ringEquiv_lt_one_iff₅ {F : Type} [Field F] (O O' : ValuationSubring F) (f : F ≃+* F)
    (h : ∀ a, f a ∈ O' ↔ a ∈ O) (a : F) : O'.valuation (f a) < 1 ↔ O.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h,
    map_eq_zero_iff _ f.injective]

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [IsGalois F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place isFractionRing_integralClosure_place finite_integralClosure_place isTorsionFree_integralClosure

theorem place_eq_of_prime_eq (Q Q' : HPlace K F) (hQ : LNormA_res (F' := F') Q = P)
    (hQ' : LNormA_res (F' := F') Q' = P)
    (h : ∀ r : integralClosure P.1 F, Q.1.valuation (r : F) < 1 ↔ Q'.1.valuation (r : F) < 1) :
    Q = Q' := by
  have hv : heightOnePrimeOfPlaceAbove P Q hQ = heightOnePrimeOfPlaceAbove P Q' hQ' := by
    apply HeightOneSpectrum.ext
    ext r
    change r ∈ LNormD_m P Q hQ ↔ r ∈ LNormD_m P Q' hQ'
    rw [LNormD_mem_m, LNormD_mem_m]
    exact h r
  rw [← placeAboveOfHeightOnePrime_v P Q hQ, ← placeAboveOfHeightOnePrime_v P Q' hQ', hv]

theorem card_decompositionGroup_place_above [IsAlgClosed K] (hF : IsFunField K F) (Q : HPlace K F)
    (hQ : LNormA_res (F' := F') Q = P) :
    Nat.card (valuationDecompositionGroup (F' := F') Q.1) =
      (IsLocalRing.maximalIdeal P.1).ramificationIdx' (heightOnePrimeOfPlaceAbove P Q hQ).asIdeal := by
  classical
  let B := integralClosure P.1 F
  letI := IsIntegralClosure.MulSemiringAction P.1 F' F B
  haveI : Module.Free P.1 B := Module.free_of_finite_type_torsion_free'
  haveI : IsGaloisGroup (F ≃ₐ[F'] F) P.1 B := IsGaloisGroup.of_isFractionRing _ P.1 B F' F
  set p := IsLocalRing.maximalIdeal P.1
  set v := heightOnePrimeOfPlaceAbove P Q hQ
  haveI : v.asIdeal.LiesOver p := LNormC_liesOver (O := P.1) v
  haveI : v.asIdeal.IsPrime := v.isPrime
  have hsmul : ∀ (σ : F ≃ₐ[F'] F) (b : B), ((σ • b : B) : F) = σ (b : F) := fun σ b =>
    algebraMap_galRestrict_apply (A := P.1) (K := F') (L := F) (B := B) σ b
  have hstab : (MulAction.stabilizer (F ≃ₐ[F'] F) v.asIdeal) = valuationDecompositionGroup (F' := F') Q.1 := by
    ext σ
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hσ
      let Q2 : HPlace K F := ⟨Q.1.comap (σ : F →+* F), fun c => by
          rw [ValuationSubring.mem_comap]
          change σ (algebraMap K F c) ∈ Q.1
          rw [IsScalarTower.algebraMap_apply K F' F, AlgEquiv.commutes,
            ← IsScalarTower.algebraMap_apply K F' F]
          exact Q.2.1 c,
        fun htop => Q.2.2 (by
          rw [eq_top_iff]; intro a _
          have : σ.symm a ∈ Q.1.comap (σ : F →+* F) := by rw [htop]; trivial
          rw [ValuationSubring.mem_comap] at this
          simpa using this)⟩
      have hmem2 : ∀ a : F, a ∈ Q2.1 ↔ σ a ∈ Q.1 := fun a => ValuationSubring.mem_comap
      have hQ2 : LNormA_res (F' := F') Q2 = P := by
        apply LNormA_res_eq
        intro a
        rw [hmem2, AlgEquiv.commutes, ← LNormA_mem_res Q a, hQ]
      have heq := place_eq_of_prime_eq P Q Q2 hQ hQ2 (fun r => by
        rw [← valuation_ringEquiv_lt_one_iff₅ Q2.1 Q.1 σ.toRingEquiv (fun a => (hmem2 a).symm) (r : F)]
        change _ ↔ Q.1.valuation (σ (r : F)) < 1
        rw [← hsmul σ r]
        have h1 : ∀ b : B, Q.1.valuation (b : F) < 1 ↔ b ∈ v.asIdeal := fun b =>
          (LNormD_mem_m P Q hQ b).symm
        rw [h1, h1]
        have := Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := v.asIdeal) (x := r)
        rw [hσ] at this
        exact this.symm)
      intro a
      have : a ∈ Q2.1 ↔ a ∈ Q.1 := by rw [← heq]
      rw [← this, hmem2]
    · intro hσ
      have hσ' : σ⁻¹ ∈ valuationDecompositionGroup (F' := F') Q.1 := inv_mem hσ
      ext b
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have h1 : ∀ b : B, b ∈ v.asIdeal ↔ Q.1.valuation (b : F) < 1 := fun b =>
        LNormD_mem_m P Q hQ b
      rw [h1, h1, hsmul]
      exact valuation_ringEquiv_lt_one_iff₅ Q.1 Q.1 (σ⁻¹).toRingEquiv hσ' (b : F)
  rw [← hstab]
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hpS : p.map (algebraMap P.1 B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hfi := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B (F ≃ₐ[F'] F)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p v.asIdeal (F ≃ₐ[F'] F),
    Ideal.inertiaDegIn_eq_inertiaDeg p v.asIdeal (F ≃ₐ[F'] F), inertiaDeg_place_eq_one P hF v, mul_one,
    ← Ideal.ramificationIdx'_eq_ramificationIdx' (p := p) (q := v.asIdeal) hpS] at hfi
  have horb := Algebra.IsInvariant.orbit_eq_primesOver P.1 B (F ≃ₐ[F'] F) p v.asIdeal
  have hos := Subgroup.card_mul_index (MulAction.stabilizer (F ≃ₐ[F'] F) v.asIdeal)
  rw [MulAction.index_stabilizer, horb] at hos
  rw [← hfi, mul_comm] at hos
  have hne : (p.primesOver B).ncard ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfi
    exact (Nat.card_pos (α := F ≃ₐ[F'] F)).ne' hfi.symm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) hos

end

end G
end PadicSections
