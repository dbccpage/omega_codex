import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.FrobeniusLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

section
variable {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K)) (φ : HE.Cl K1 ≃+* HE.Cl K)

theorem mem_below_comap_iff (hφ : ∀ x : K1, φ (algebraMap K1 (HE.Cl K1) x) = ((RingEquiv.refl K1) x : HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) (y : K1) :
    y ∈ HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) ↔ (y : HE.Cl K) ∈ w := by
  show φ (algebraMap K1 (HE.Cl K1) y) ∈ w ↔ _
  rw [hφ]
  rfl

theorem below_comap_comap_algebraMap (hφ : ∀ x : K1, φ (algebraMap K1 (HE.Cl K1) x) = ((RingEquiv.refl K1) x : HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) :
    (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K))).comap (algebraMap K K1) = HE.below w := by
  ext k
  rw [ValuationSubring.mem_comap, mem_below_comap_iff K1 φ hφ]
  rfl

theorem comap_closure_equiv_ne_top (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    w.comap (φ : HE.Cl K1 →+* HE.Cl K) ≠ ⊤ := by
  intro h
  apply hw
  ext a
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have : φ.symm a ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) := by rw [h]; trivial
  simpa using this

end

end FunctionFieldLFunctionRoots
end G
end PadicSections
