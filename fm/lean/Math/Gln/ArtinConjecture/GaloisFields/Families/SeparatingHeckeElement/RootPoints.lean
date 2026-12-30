import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.Degree
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.MinimalPrimeEtale

theorem min_of_bot {R X : Type} [CommRing R] [CommRing X] [Algebra R X] [Algebra.IsIntegral R X]
    (Q : Ideal X) [Q.IsPrime] (h : Q.comap (algebraMap R X) = ⊥) : Q ∈ minimalPrimes X := by
  obtain ⟨Q', hQ', hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal X)) (J := Q) bot_le
  have : Q'.IsPrime := hQ'.1.1
  have e : Q' = Q := by
    by_contra hne
    obtain ⟨a, haQ, haQ'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
    have hlt := CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) hle ⟨haQ, haQ'⟩
      (Algebra.IsIntegral.isIntegral a)
    rw [h] at hlt
    exact not_lt_bot hlt
  rw [← e]
  exact hQ'

theorem y_aeval {R X L : Type} [CommRing R] [CommRing X] [Algebra R X] [CommRing L] (y : X →+* L) (t : X)
    (f : R[X]) : y (aeval t f) = (f.map (y.comp (algebraMap R X))).eval (y t) := by
  rw [aeval_def, eval_map, hom_eval₂]

section core
variable {R X L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
  [CommRing X] [Algebra R X] [Module.Finite R X] [Field L] [IsAlgClosed L]

theorem quot_facts (Q : Ideal X) (h : Q.comap (algebraMap R X) = ⊥) :
    Module.Finite R (X ⧸ Q) ∧ FaithfulSMul R (X ⧸ Q) := by
  refine ⟨Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap Ideal.Quotient.mk_surjective, ?_⟩
  rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot, IsScalarTower.algebraMap_eq R X (X ⧸ Q),
    Ideal.Quotient.algebraMap_eq,
    ← RingHom.comap_ker, Ideal.mk_ker]
  exact h

theorem root_pt (h11 : ArtinGalois.FA.CharpolyRootsAtPoint) (Q : Ideal X) [Q.IsPrime] (h : Q.comap (algebraMap R X) = ⊥) (t : X)
    (x : R →+* L) (r : L) (hr : ((minpoly R (Ideal.Quotient.mk Q t)).map x).IsRoot r) :
    ∃ z : X →+* L, z.comp (algebraMap R X) = x ∧ z t = r ∧ Q ≤ RingHom.ker z := by
  obtain ⟨hfin, hfa⟩ := quot_facts (R := R) Q h
  have hI : IsIntegral R (Ideal.Quotient.mk Q t) := IsIntegral.of_finite R _
  have hd : 0 < (minpoly R (Ideal.Quotient.mk Q t)).natDegree := minpoly.natDegree_pos hI
  have hle := ArtinGaloisProofs.F8A_deg.natDegree_minpoly_le (B := R) (Z := X ⧸ Q) (Ideal.Quotient.mk Q t)
  have hk : 0 < Module.finrank R (X ⧸ Q) / (minpoly R (Ideal.Quotient.mk Q t)).natDegree := Nat.div_pos hle hd
  have h1 := (h11 R (X ⧸ Q) L (Ideal.Quotient.mk Q t) x).1 r
  obtain ⟨z, hz, hzt⟩ := h1.1 (by
    show eval r _ = 0
    rw [Polynomial.map_pow, eval_pow, hr.eq_zero, zero_pow hk.ne'])
  refine ⟨z.comp (Ideal.Quotient.mk Q), ?_, hzt, fun a ha => ?_⟩
  · rw [RingHom.comp_assoc, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq]; exact hz
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end core
end ArtinGaloisProofs.MinimalPrimeEtale
