import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.IntegralElements

namespace PadicSections
namespace G
open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E] (A : ValuationSubring K) [Algebra A E]
  [IsScalarTower A K E]

@[instance_reducible]
noncomputable def integralClosureGaloisAction : MulSemiringAction (E ≃ₐ[K] E) (integralClosure A E) where
  smul g b := ⟨g b, IsIntegral.map ((g : E →ₐ[K] E).restrictScalars A) b.2⟩
  one_smul b := Subtype.ext rfl
  mul_smul g h b := Subtype.ext rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g a b := Subtype.ext (map_add g _ _)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g a b := Subtype.ext (map_mul g _ _)

theorem exists_frobenius_congr_on_integral [IsGalois K E] (w : ValuationSubring E)
    (hw : w.comap (algebraMap K E) = A) [Finite (IsLocalRing.ResidueField A)] (k : ℕ) :
    ∃ τ : E ≃ₐ[K] E, ∀ b : E, IsIntegral A b →
      w.valuation (τ b - b ^ (Nat.card (IsLocalRing.ResidueField A) ^ k)) < 1 := by
  letI := integralClosureGaloisAction (K := K) (E := E) A
  have hsm : ∀ (g : E ≃ₐ[K] E) (b : integralClosure A E),
      ((g • b : integralClosure A E) : E) = g b := fun _ _ => rfl
  haveI : SMulCommClass (E ≃ₐ[K] E) A (integralClosure A E) := ⟨fun g a b => Subtype.ext (by
    rw [hsm]
    change g (a • (b : E)) = a • ((g • b : integralClosure A E) : E)
    rw [hsm, Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A K E, map_mul,
      AlgEquiv.commutes])⟩
  letI : TopologicalSpace (integralClosure A E) := ⊥
  haveI : DiscreteTopology (integralClosure A E) := ⟨rfl⟩
  haveI : ContinuousSMul (E ≃ₐ[K] E) (integralClosure A E) :=
    (continuousSMul_iff_stabilizer_isOpen (X := integralClosure A E)).2 (fun b => by
      convert stabilizer_isOpen_of_isIntegral (K := K) (L := E) (b : E) using 2
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, hsm,
        AlgEquiv.smul_def])
  haveI : Algebra.IsInvariant A (integralClosure A E) (E ≃ₐ[K] E) := ⟨fun b hb => by
    have hfix : (b : E) ∈ IntermediateField.fixedField (⊥ : IntermediateField K E).fixingSubgroup := by
      rintro ⟨g, -⟩
      have := congrArg Subtype.val (hb g)
      rw [hsm] at this
      exact this
    rw [InfiniteGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at hfix
    obtain ⟨k, hk⟩ := hfix
    have hbi : IsIntegral A (b : E) := b.2
    rw [← hk, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K E).injective] at hbi
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hbi
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap A E a = _
    rw [IsScalarTower.algebraMap_apply A K E, ha, hk]⟩
  let ψ : integralClosure A E →+* w :=
    (algebraMap (integralClosure A E) E).codRestrict w (fun b => mem_valuationSubring_of_isIntegral_comap A w hw b.2)
  let Q : Ideal (integralClosure A E) := (IsLocalRing.maximalIdeal w).comap ψ
  have hQ : ∀ b : integralClosure A E, b ∈ Q ↔ w.valuation (b : E) < 1 :=
    fun b => w.valuation_lt_one_iff (ψ b)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  let P : Ideal A := Q.under A
  haveI : Q.LiesOver P := ⟨rfl⟩
  have hP : P = IsLocalRing.maximalIdeal A := by
    ext a
    rw [A.valuation_lt_one_iff a, ← valuation_algebraMap_lt_one_iff_of_comap_eq A w hw]
    change algebraMap A (integralClosure A E) a ∈ Q ↔ _
    rw [hQ]
    change w.valuation (algebraMap A E a) < 1 ↔ _
    rw [IsScalarTower.algebraMap_apply A K E]
    rfl
  haveI : P.IsMaximal := hP ▸ IsLocalRing.maximalIdeal.isMaximal A
  haveI : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (by
    change (Q.under A).IsMaximal; infer_instance)
  letI : Field (A ⧸ P) := Ideal.Quotient.field P
  letI : Field (integralClosure A E ⧸ Q) := Ideal.Quotient.field Q
  have e : (A ⧸ P) ≃+* IsLocalRing.ResidueField A := Ideal.quotEquivOfEq hP
  haveI : Finite (A ⧸ P) := Finite.of_equiv _ e.toEquiv.symm
  letI : Fintype (A ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (A ⧸ P) = Nat.card (IsLocalRing.ResidueField A) := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr e.toEquiv
  haveI : Algebra.IsIntegral (A ⧸ P) (integralClosure A E ⧸ Q) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver Q P
  haveI : Algebra.IsAlgebraic (A ⧸ P) (integralClosure A E ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := E ≃ₐ[K] E) P Q
    (FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ P) (integralClosure A E ⧸ Q) ^ k)
  refine ⟨τ.1, fun b hb => ?_⟩
  have h1 := congrArg (fun f => f (Ideal.Quotient.mk Q ⟨b, hb⟩)) hτ
  simp only [Ideal.Quotient.stabilizerHom_apply, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h1
  rw [← map_pow, Ideal.Quotient.eq, hQ, hcard] at h1
  exact h1

end G
end PadicSections
