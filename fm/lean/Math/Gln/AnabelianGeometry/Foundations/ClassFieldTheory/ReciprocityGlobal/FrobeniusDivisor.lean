import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ValueUniqueness
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem constantExtAutDivisor_sig {p : ℕ} (ph : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); (constantExtAut (p := p) ph).σ = constantExtRingEquiv ph := rfl

theorem constantExtAutDivisor_over {p : ℕ} (ph : GK K) {x : B.HPlace ka K}
    {P : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))}
    (h : constantExtensionPlaceOver x P.1) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); constantExtensionPlaceOver x (B.HPlace.push (constantExtAut ph) P).1 := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro a
  rw [← h a]
  have e : (constantExtRingEquiv ph).symm (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) =
      ⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ := by
    apply Subtype.ext
    rw [constantExtRingEquiv_symm]
    exact ph.symm.commutes a
  show (constantExtAut ph).σ.symm.toRingHom _ ∈ P.1 ↔ _
  rw [constantExtAutDivisor_sig]
  exact Iff.of_eq (congrArg (· ∈ P.1) e)

theorem constantExtAutDivisor_frob {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (ph : GK K)
    (hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) (c : Cl K)
    (hc : c ∈ ClosureConstantField (K := K) p) : ph c = c ^ Nat.card ka := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  haveI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  let S := RingHom.eqLocusField (ph : Cl K →+* Cl K) (iterateFrobenius (Cl K) p k)
  have hle : ClosureConstantField (K := K) p ≤ S := Subfield.closure_le.2 fun d hd => by
    show ph d = iterateFrobenius (Cl K) p k d
    rw [iterateFrobenius_def, ← hq]; exact hph d hd
  have h2 : (ph : Cl K →+* Cl K) c = iterateFrobenius (Cl K) p k c := hle hc
  rw [iterateFrobenius_def, ← hq] at h2
  exact h2

theorem constantExtAutDivisor_val {p : ℕ} (ph : GK K) (a : K)
    (P : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (c : ClosureConstantField (K := K) p)
    (h : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K);
      PadicSections.V.IsValueAtPlace P (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) c) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    PadicSections.V.IsValueAtPlace (B.HPlace.push (constantExtAut ph) P)
      (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) ⟨ph c, galois_apply_of_mem_closureConstantField ph c c.2⟩ := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  unfold PadicSections.V.IsValueAtPlace at *
  have e : (constantExtAut ph).σ.symm ((⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) -
      algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) ⟨ph c, galois_apply_of_mem_closureConstantField ph c c.2⟩) =
      (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) - algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) c := by
    rw [constantExtAutDivisor_sig]
    apply Subtype.ext
    rw [constantExtRingEquiv_symm, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, coe_algebraMap_closureConstantField₂,
      coe_algebraMap_closureConstantField₂, map_sub, AlgEquiv.symm_apply_apply]
    congr 1
    exact ph.symm.commutes a
  have h3 := (B.HPlace.push_lt_iff (constantExtAut ph) P ((⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) -
      algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) ⟨ph c, galois_apply_of_mem_closureConstantField ph c c.2⟩) 1).2
    (by rw [map_one, e, map_one]; exact h)
  simpa using h3

theorem divisor_relation_of_frobenius_quotient {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    (ph : GK K) {n : ℕ} (y : Cl K) (u h : constantExtensionSubfield p K) (hu : (u : Cl K) * y ^ Nat.card ka = ph y)
    (hyh : y ^ n = (h : Cl K))
    {U H : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))}
    (hU : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) u U)
    (hH : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) h H) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    (n : ℤ) • U + (Nat.card ka : ℤ) • H = B.HDiv.push (constantExtAut ph) H := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨-, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  have e : u ^ n * h ^ Nat.card ka = (constantExtAut ph).σ h := by
    rw [constantExtAutDivisor_sig]
    apply Subtype.ext
    rw [constantExtRingEquiv_apply]
    push_cast
    rw [← hyh, ← pow_mul, mul_comm n, pow_mul, ← mul_pow, hu, map_pow]
  have h2 := isDivOf_push₄ (constantExtAut ph) hH
  rw [← e] at h2
  exact isDivOf_unique₈ hF (isDivOf_mul₁₁ (isDivOf_pow₉ hU n) (isDivOf_pow₉ hH _)) h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
