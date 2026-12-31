import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceFibres

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem constantExtensionPlacesOverFinite_kSet {p : ℕ} (hp : p.Prime) [CharP ka p] :
    kSet (K := K) p = constSet ka (Cl K) := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  ext z
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    rw [hq, ← pow_mul, mul_comm]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₉ h k
  · rintro ⟨n, hn, h⟩
    refine ⟨(k : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k.ne_zero (by omega)), ?_⟩
    rw [pow_mul, ← hq]; exact h

theorem closureConstantField_of_charP {p : ℕ} (hp : p.Prime) [CharP ka p] :
    ClosureConstantField (K := K) p = closureConstantSubfield ka K := by
  unfold ClosureConstantField closureConstantSubfield
  rw [constantExtensionPlacesOverFinite_kSet (ka := ka) hp]

theorem constantExtensionPlacesOverFinite_L {p : ℕ} (hp : p.Prime) [CharP ka p] :
    (ConstantFieldCompositum₃ ka K).toSubfield = constantExtensionSubfield p K := by
  rw [ConstantFieldCompositum₃, IntermediateField.adjoin_toSubfield, constantExtensionSubfield, closureConstantField_of_charP (ka := ka) hp, closureConstantSubfield]
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    · exact Subfield.subset_closure (Or.inr (Subfield.subset_closure hz))
  · refine Subfield.closure_le.2 ?_
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    · refine (Subfield.closure_le.2 ?_) hz
      intro c hc
      exact Subfield.subset_closure (Or.inr hc)

theorem constantExtensionPlacesOverFinite_holds : ConstantExtensionPlacesOverFinite := by
  intro p hp ka K _ _ _ _ _ hK x
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  letI := constantExtensionAlgebra ka K
  have hLe := constantExtensionPlacesOverFinite_L (ka := ka) (K := K) hp
  have hkb := closureConstantField_of_charP (ka := ka) (K := K) hp
  let f : (ConstantFieldCompositum₃ ka K) →+* (constantExtensionSubfield p K) := Subfield.inclusion hLe.le
  have hf : ∀ z : ConstantFieldCompositum₃ ka K, ((f z : constantExtensionSubfield p K) : Cl K) = z := fun _ => rfl
  have hfs : Function.Surjective f := by
    intro z
    have hz : (z : Cl K) ∈ (ConstantFieldCompositum₃ ka K).toSubfield := by rw [hLe]; exact z.2
    exact ⟨⟨z, hz⟩, rfl⟩
  let Φ : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := fun P =>
    ⟨P.1.comap f, fun c => by
      show f (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) ∈ P.1
      have hc : (c : Cl K) ∈ ClosureConstantField (K := K) p := by rw [hkb]; exact c.2
      have := P.2.1 ⟨c, hc⟩
      convert this using 1
      exact Subtype.ext rfl, fun h => by
      apply P.2.2
      ext z
      obtain ⟨z', rfl⟩ := hfs z
      have : z' ∈ P.1.comap f := by rw [h]; trivial
      simpa using this⟩
  have hΦ : Function.Injective Φ := by
    intro P P' h
    have h1 : P.1.comap f = P'.1.comap f := congrArg Subtype.val h
    apply Subtype.ext
    ext z
    obtain ⟨z', rfl⟩ := hfs z
    have := SetLike.ext_iff.1 h1 z'
    simpa using this
  have hfin := ((PlaceFiberCount.kkMain ka K hK).2 x.1 x.2.2).1
  have hsub : {P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) | constantExtensionPlaceOver x P.1} ⊆
      Φ ⁻¹' {Q | Q.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = x.1} := by
    intro P hP
    show (P.1.comap f).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = x.1
    ext a
    show f (algebraMap K (ConstantFieldCompositum₃ ka K) a) ∈ P.1 ↔ a ∈ x.1
    rw [← hP a]
    rfl
  have hS := (hfin.preimage hΦ.injOn).subset hsub
  exact ⟨hS.toFinset, fun P => by simp⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
