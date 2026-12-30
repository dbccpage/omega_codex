import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
open scoped IntermediateField
noncomputable section

theorem sa_lift {R S E : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [Field E]
    [IsAlgClosed E] (hi : Function.Injective (algebraMap R S)) (ψ : R →+* E) :
    ∃ Φ : S →+* E, ∀ r : R, Φ (algebraMap R S r) = ψ r := by
  have hP := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ψ) ⊥ (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hi]; exact bot_le)
  have : Q.LiesOver (RingHom.ker ψ) := ⟨hQP.symm⟩
  let _ : Algebra (R ⧸ RingHom.ker ψ) E := (RingHom.kerLift ψ).toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker ψ) E :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective ψ)
  have : Algebra.IsIntegral (R ⧸ RingHom.ker ψ) (S ⧸ Q) := Algebra.IsIntegral.tower_top R
  have : FaithfulSMul (R ⧸ RingHom.ker ψ) (S ⧸ Q) := inferInstance
  have : Module.IsTorsionFree (R ⧸ RingHom.ker ψ) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Module.IsTorsionFree (R ⧸ RingHom.ker ψ) E :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (R ⧸ RingHom.ker ψ) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker ψ] E := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => f.commutes (Ideal.Quotient.mk _ r)⟩

theorem sa_ext {R Ω E : Type} [CommRing R] [Field Ω] [Algebra R Ω] [Field E] [IsAlgClosed E]
    (hi : Function.Injective (algebraMap R Ω)) (ψ : R →+* E) : ∃ (S : Subring Ω) (Φ : S →+* E),
    (∀ r : R, ∃ h : algebraMap R Ω r ∈ S, Φ ⟨_, h⟩ = ψ r) ∧
      ∀ (t : Ω) (d : R), ψ d ≠ 0 → IsIntegral R (algebraMap R Ω d * t) → t ∈ S := by
  obtain ⟨Φ0, h0⟩ := sa_lift (S := integralClosure R Ω) (fun a b h => hi (congrArg Subtype.val h)) ψ
  let A : Subring Ω := (integralClosure R Ω).toSubring
  let Φ1 : A →+* E := Φ0
  have hP := RingHom.ker_isPrime Φ1
  let S := (LocalSubring.ofPrime A (RingHom.ker Φ1)).toSubring
  have hu : ∀ y : (RingHom.ker Φ1).primeCompl, IsUnit (Φ1 y) := fun y => Ne.isUnit y.2
  refine ⟨S, IsLocalization.lift (M := (RingHom.ker Φ1).primeCompl) hu, fun r => ?_, fun t d hd ht => ?_⟩
  · exact ⟨LocalSubring.le_ofPrime A _ ((integralClosure R Ω).algebraMap_mem r),
      (IsLocalization.lift_eq hu (algebraMap R (integralClosure R Ω) r)).trans (h0 r)⟩
  · have h1 : (algebraMap R (integralClosure R Ω) d : A) ∈ (RingHom.ker Φ1).primeCompl := fun h =>
      hd ((h0 d).symm.trans h)
    obtain ⟨v, hv⟩ := (IsLocalization.map_units (R := A) (M := (RingHom.ker Φ1).primeCompl) S ⟨_, h1⟩).exists_left_inv
    have h2 : (v : Ω) * algebraMap R Ω d = 1 := congrArg Subtype.val hv
    have h3 : t = v * (algebraMap R Ω d * t) := by rw [← mul_assoc, h2, one_mul]
    rw [h3]
    exact mul_mem v.2 (LocalSubring.le_ofPrime A _ ht)

theorem sa_deg {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] {c : K} (hc : c ≠ 0)
    (z : E) : (minpoly K (algebraMap K E c * z)).natDegree = (minpoly K z).natDegree := by
  have h : K⟮algebraMap K E c * z⟯ = K⟮z⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact mul_mem (IntermediateField.algebraMap_mem _ c) (IntermediateField.mem_adjoin_simple_self K z)
    · have h1 := mul_mem (IntermediateField.algebraMap_mem K⟮algebraMap K E c * z⟯ c⁻¹)
        (IntermediateField.mem_adjoin_simple_self K (algebraMap K E c * z))
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), h]

theorem sa_poly {k : Type} [Field k] (A : Subring k) (q : k[X]) (h : ∀ i : ℕ, q.coeff i ∈ A) :
    ∃ q0 : A[X], q0.map A.subtype = q :=
  (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩)

theorem exists_monic_bivariate_lift_subring {k : Type} [Field k] (A : Subring k) (G : k[X][X]) (hm : G.Monic)
    (h : ∀ i j : ℕ, (G.coeff i).coeff j ∈ A) :
    ∃ G0 : A[X][X], G0.map (mapRingHom A.subtype) = G ∧ G0.natDegree = G.natDegree ∧ G0.Monic :=
  lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun i => sa_poly A _ (h i)) hm

theorem sa_coeffs {k : Type} [Field k] (G : k[X][X]) :
    ∃ C : Finset k, ∀ A : Subring k, (C : Set k) ⊆ A → ∀ i j : ℕ, (G.coeff i).coeff j ∈ A := by
  classical
  refine ⟨G.coeffs.biUnion fun q => q.coeffs, fun A hA i j => ?_⟩
  by_cases h : (G.coeff i).coeff j = 0
  · rw [h]; exact zero_mem _
  have h1 : G.coeff i ≠ 0 := fun e => h (by rw [e, coeff_zero])
  exact hA (Finset.mem_biUnion.2 ⟨_, coeff_mem_coeffs h1, coeff_mem_coeffs h⟩)

end
end AbsoluteGrothendieck.ClassGroupPTorsion
