import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Reduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem isSeparable_of_mem_constantExtensionSubfield {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (z : HE.Cl K)
    (hz : z ∈ constantExtensionSubfield p K) : IsSeparable K z := by
  have hk : ∀ x ∈ HE.kSet (K := K) p, x ∈ (separableClosure K (HE.Cl K)).toSubfield := by
    rintro x ⟨n, hn, hx⟩
    rw [IntermediateField.mem_toSubfield, mem_separableClosure_iff]
    set P : K[X] := X ^ (p ^ n) - X with hP
    have hder : derivative P = -1 := by
      simp [hP, derivative_X_pow, CharP.cast_eq_zero]
      omega
    have hsep : P.Separable := by
      rw [Polynomial.separable_def, hder]
      exact isCoprime_one_right.neg_right
    exact hsep.of_dvd (minpoly.dvd K x (by simp [hP, hx]))
  have h1 : ClosureConstantField (K := K) p ≤ (separableClosure K (HE.Cl K)).toSubfield := Subfield.closure_le.2 hk
  have h2 : constantExtensionSubfield p K ≤ (separableClosure K (HE.Cl K)).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro x (⟨a, rfl⟩ | hx)
    · exact (separableClosure K (HE.Cl K)).algebraMap_mem a
    · exact h1 hx
  exact mem_separableClosure_iff.1 (h2 hz)

theorem orderPHeckePullback_of_heckePullback (hP : HeckeCharacterPullback) : OrderPHeckePullback := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi ch hch f K1 hCE hfd hKN ka1 _ _ _ _ hK1 hcard pi1 hpi1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hsep : Algebra.IsSeparable K K1 :=
    ⟨fun z => CompatibilityTheory.IsSeparable.of_algHom K1.val (isSeparable_of_mem_constantExtensionSubfield p _ (hKN _ z.2))⟩
  obtain ⟨ch1, hH1, hrel, hord, -⟩ := hP l p hp hlp ka K hK pi hpi K1 hfd hsep ka1 hK1 pi1 hpi1
    ∅ ∅ (fun w => by simp) ch hch.1
  exact ⟨ch1, ⟨hH1, hord p hch.2⟩, hrel⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
