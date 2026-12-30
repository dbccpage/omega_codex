import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.FixedField
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.FiniteGaloisStatement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ValueUniqueness
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.FiniteGalois

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem separableCoverExists_of (hb : StableSeparableCoverFiniteGalois) : SeparableCoverExists := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin he
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨F0, T, hsep, hTF, hspan, hkey, hstab⟩ :=
    key_fixed_field_properties hp et.ker et.normal_ker het
  set N := Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪
    (T : Set (Cl K))) with hNdef
  have hLN : constantExtensionSubfield p K ≤ N := Subfield.closure_mono Set.subset_union_left
  have hF0N : F0 ⊆ N := hspan N (fun x hx => Subfield.subset_closure (Or.inl (Or.inl hx)))
    (fun x hx => Subfield.subset_closure (Or.inr hx))
  have hst : ∀ s : GK K, ∀ z ∈ N, s z ∈ N := by
    intro s z hz
    have hle : N ≤ N.comap (s : Cl K →+* Cl K) := by
      refine Subfield.closure_le.2 ?_
      rintro x ((⟨a, rfl⟩ | hx) | hx)
      · show s (algebraMap K (Cl K) a) ∈ N
        rw [s.commutes]
        exact Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
      · exact Subfield.subset_closure (Or.inl (Or.inr (galois_apply_of_mem_closureConstantField s x hx)))
      · exact hF0N (hstab s x (hTF x hx))
    exact hle hz
  refine ⟨N, ⟨hLN, hst, fun s hs => ⟨fun hfix => ?_, fun h1 => ?_⟩, ⟨(T : Set (Cl K)), T.finite_toSet, rfl⟩⟩,
    fun h => hb p hp ka K hK N h (T : Set (Cl K)) T.finite_toSet (fun t ht => hsep t ht) rfl hst⟩
  · exact (hkey s).1 (fun y hy => hfix y (hF0N hy))
  · have hsH : s ∈ et.ker := h1
    have hF := (hkey s).2 hsH
    intro z hz
    have hle : N ≤ RingHom.eqLocusField (s : Cl K →+* Cl K) (RingHom.id (Cl K)) := by
      refine Subfield.closure_le.2 ?_
      rintro x ((⟨a, rfl⟩ | hx) | hx)
      · exact hs _ (constantExtensionSubfield_K a)
      · exact hs x (constantExtensionSubfield_k p K hx)
      · exact hF x (hTF x hx)
    exact hle hz

theorem separableCoverExists_holds : SeparableCoverExists := separableCoverExists_of stableSeparableCoverFiniteGalois_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
