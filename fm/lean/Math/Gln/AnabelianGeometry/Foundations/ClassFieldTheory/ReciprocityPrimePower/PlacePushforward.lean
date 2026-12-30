import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ValueUniqueness
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Coboundary

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem coe_subfield_inclusion {k N : Subfield (Cl K)} (h : k ≤ N) (c : k) :
    ((Subfield.inclusion h c : N) : Cl K) = (c : Cl K) := by
  unfold Subfield.inclusion
  rw [RingHom.codRestrict_apply]
  rfl

theorem coe_algebraMap_subfieldInclusionAlgebra {k N : Subfield (Cl K)} (h : k ≤ N) (c : k) :
    ((@algebraMap k N _ _ (SubfieldInclusionAlgebra h) c : N) : Cl K) = (c : Cl K) := by
  unfold SubfieldInclusionAlgebra
  rw [RingHom.algebraMap_toAlgebra, coe_subfield_inclusion]

def stableSubfieldRingEquiv (N : Subfield (Cl K)) (hN : ∀ s : GK K, ∀ z ∈ N, s z ∈ N) (s : GK K) : N ≃+* N where
  toFun z := ⟨s (z : Cl K), hN s _ z.2⟩
  invFun z := ⟨s⁻¹ (z : Cl K), hN s⁻¹ _ z.2⟩
  left_inv z := Subtype.ext (s.symm_apply_apply (z : Cl K))
  right_inv z := Subtype.ext (s.apply_symm_apply (z : Cl K))
  map_mul' a b := Subtype.ext (map_mul s (a : Cl K) (b : Cl K))
  map_add' a b := Subtype.ext (map_add s (a : Cl K) (b : Cl K))

theorem stableSubfieldRingEquiv_apply (N : Subfield (Cl K)) (hN : ∀ s : GK K, ∀ z ∈ N, s z ∈ N) (s : GK K)
    (z : N) : ((stableSubfieldRingEquiv N hN s z : N) : Cl K) = s (z : Cl K) := rfl

theorem stableSubfieldRingEquiv_symm (N : Subfield (Cl K)) (hN : ∀ s : GK K, ∀ z ∈ N, s z ∈ N) (s : GK K)
    (z : N) : (((stableSubfieldRingEquiv N hN s).symm z : N) : Cl K) = s.symm (z : Cl K) := rfl

def stableSubfieldAut {p : ℕ} (N : Subfield (Cl K)) (hk : ClosureConstantField (K := K) p ≤ N)
    (hN : ∀ s : GK K, ∀ z ∈ N, s z ∈ N) (s : GK K) :
    (letI := SubfieldInclusionAlgebra hk; B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) N) :=
  letI := SubfieldInclusionAlgebra hk
  ⟨stableSubfieldRingEquiv N hN s, fun c => ⟨⟨s (c : Cl K), galois_apply_of_mem_closureConstantField s c c.2⟩, by
      apply Subtype.ext
      rw [stableSubfieldRingEquiv_apply, coe_algebraMap_subfieldInclusionAlgebra, coe_algebraMap_subfieldInclusionAlgebra]⟩,
    fun c => ⟨⟨s.symm (c : Cl K), galois_apply_of_mem_closureConstantField s.symm c c.2⟩, by
      apply Subtype.ext
      rw [stableSubfieldRingEquiv_symm, coe_algebraMap_subfieldInclusionAlgebra, coe_algebraMap_subfieldInclusionAlgebra]⟩⟩

theorem push_place_eq_comap_act {p : ℕ} (N : Subfield (Cl K)) (hk : ClosureConstantField (K := K) p ≤ N)
    (hN : ∀ s : GK K, ∀ z ∈ N, s z ∈ N) (s : GK K)
    (P : letI := SubfieldInclusionAlgebra hk; B.HPlace (ClosureConstantField (K := K) p) N) (w : ValuationSubring (Cl K))
    (hw : w.comap (algebraMap N (Cl K)) = P.1) :
    letI := SubfieldInclusionAlgebra hk
    (act s w).comap (algebraMap N (Cl K)) = (B.HPlace.push (stableSubfieldAut N hk hN s) P).1 := by
  letI := SubfieldInclusionAlgebra hk
  ext z
  show (z : Cl K) ∈ act s w ↔ (stableSubfieldRingEquiv N hN s).symm z ∈ P.1
  rw [← hw, ValuationSubring.mem_comap, mem_act_valuationSubring_iff]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
