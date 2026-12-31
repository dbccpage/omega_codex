import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.Descent

noncomputable section

namespace PadicSections
namespace G

open B

def kummerDescentLocalStep : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz →
    ∀ F : IntermediateField L A, FiniteDimensional L F → IsGalois L F →
      (∃ a : ℕ, Module.finrank L F = l ^ a) → (∀ V, ∀ x ∈ F, cz V x = x) →
      twUnramOff k L A (∅ : Set (HPlace k L)) F

theorem mem_of_isSeparable_of_fixed_by_fixingSubgroup {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (K : IntermediateField L A) {x : A} (hs : IsSeparable L x)
    (hf : ∀ σ ∈ K.fixingSubgroup, σ x = x) : x ∈ K := by
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.tower_top (K := L) K
  have : IsAlgClosure K A := ⟨inferInstance, inferInstance⟩
  have hsK : IsSeparable K x := IsSeparable.tower_top K hs
  have hroot : ∀ y ∈ ((minpoly K x).map (algebraMap K A)).roots, y = x := by
    intro y hy
    have hy0 : Polynomial.aeval y (minpoly K x) = 0 := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hsK.isIntegral)),
        Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hy
      exact hy
    have hmy : minpoly K y = minpoly K x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hsK.isIntegral) hy0
        (minpoly.monic hsK.isIntegral)).symm
    obtain ⟨f, hf'⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := A)).1 hmy
    have hfix : (f.restrictScalars L) ∈ K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact f.commutes ⟨a, ha⟩
    have := hf _ hfix
    rw [← hf']
    exact this
  have hnd : ((minpoly K x).map (algebraMap K A)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (f := algebraMap K A) hsK)
  have hle : ((minpoly K x).map (algebraMap K A)).roots ≤ {x} :=
    (Multiset.le_iff_subset hnd).2 (fun y hy => Multiset.mem_singleton.2 (hroot y hy))
  have hcard := Multiset.card_le_card hle
  rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map,
    Multiset.card_singleton] at hcard
  have h1 : (minpoly K x).natDegree = 1 :=
    le_antisymm hcard (minpoly.natDegree_pos hsK.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
  rw [← hc]
  exact c.2

end G
end PadicSections

end
