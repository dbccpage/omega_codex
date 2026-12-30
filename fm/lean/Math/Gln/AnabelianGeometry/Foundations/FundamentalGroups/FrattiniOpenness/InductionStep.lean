import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Character

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniStepFiniteDegree

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem step_fd (hA : Algebra.IsAlgebraic L A) (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) [FiniteDimensional L (IntermediateField.fixedField H)]
    (hch : Finite {ch : H →* Multiplicative (ZMod (l ^ 1)) // IsOpen (ch.ker : Set H)}) :
    FiniteDimensional L (IntermediateField.adjoin L
      {y : twT k L A l S | y ^ l ∈ IntermediateField.fixedField H}) := by
  classical
  let C := {ch : H →* Multiplicative (ZMod (l ^ 1)) // IsOpen (ch.ker : Set H)}
  let P : C → Prop := fun c => ∃ y : twT k L A l S, ∃ hy : y ^ (l ^ 1) ∈ IntermediateField.fixedField H,
    ∃ hy0 : y ≠ 0, layerKummerCharacter hl hz 1 H ⟨y ^ (l ^ 1), hy⟩ y rfl hy0 = c.1
  let r : C → twT k L A l S := fun c => if h : P c then h.choose else 0
  have hint : ∀ x : twT k L A l S, IsIntegral L x := fun x =>
    (IntermediateField.isIntegral_iff).mpr (hA.isAlgebraic (x : A)).isIntegral
  haveI : Finite (Set.range r) := Set.finite_range r
  haveI : FiniteDimensional L (IntermediateField.adjoin L (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => hint x)
  let E := IntermediateField.fixedField H ⊔ IntermediateField.adjoin L (Set.range r)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_sup _ _
  have hle : IntermediateField.adjoin L
      {y : twT k L A l S | y ^ l ∈ IntermediateField.fixedField H} ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    by_cases y0 : y = 0
    · rw [y0]; exact E.zero_mem
    have hy1 : y ^ (l ^ 1) ∈ IntermediateField.fixedField H := by rw [pow_one]; exact hy
    let c : C := ⟨layerKummerCharacter hl hz 1 H ⟨y ^ (l ^ 1), hy1⟩ y rfl y0,
      isOpen_ker_kummerCharacter hA hl hz 1 H ⟨y ^ (l ^ 1), hy1⟩ y rfl y0⟩
    have hP : P c := ⟨y, hy1, y0, rfl⟩
    have hr : r c = hP.choose := dif_pos hP
    obtain ⟨hy', hy0', hch'⟩ := hP.choose_spec
    set y' := hP.choose with hy'def
    have hrel := kummerRelation_kummerCharacter hl hz 1 H ⟨y ^ (l ^ 1), hy1⟩ y rfl y0
    have hrel' := kummerRelation_kummerCharacter hl hz 1 H ⟨y' ^ (l ^ 1), hy'⟩ y' rfl hy0'
    rw [hch'] at hrel'
    have hq : y * y'⁻¹ ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      have e1 := hrel ⟨g, hg⟩ y rfl
      have e2 := hrel' ⟨g, hg⟩ y' rfl
      change g (y * y'⁻¹) = y * y'⁻¹
      rw [map_mul, map_inv₀, e1, e2]
      set ζ := algebraMap L (twT k L A l S) (algebraMap k L (z 1)) ^
        (Multiplicative.toAdd ((layerKummerCharacter hl hz 1 H ⟨y ^ (l ^ 1), hy1⟩ y rfl y0) ⟨g, hg⟩)).val
      have hζ : ζ ≠ 0 := by
        intro h0
        have : g y = 0 := by rw [e1, h0, zero_mul]
        exact y0 ((map_eq_zero_iff g g.injective).mp this)
      field_simp
    have hy'E : y' ∈ E := by
      rw [← hr]
      exact (le_sup_right : IntermediateField.adjoin L (Set.range r) ≤ E)
        (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hqE : y * y'⁻¹ ∈ E := (le_sup_left : IntermediateField.fixedField H ≤ E) hq
    have : y = y * y'⁻¹ * y' := by field_simp
    rw [this]
    exact E.mul_mem hqE hy'E
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

end FrattiniStepFiniteDegree
end G
end PadicSections
