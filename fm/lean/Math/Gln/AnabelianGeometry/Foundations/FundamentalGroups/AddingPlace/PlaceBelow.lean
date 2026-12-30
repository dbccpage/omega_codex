import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_primitiveRoot_succ_pow_eq {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) (a : ℕ) (ζ : k) (hζ : IsPrimitiveRoot ζ (l ^ a)) :
    ∃ y : k, y ^ l = ζ ∧ IsPrimitiveRoot y (l ^ (a + 1)) := by
  haveI : NeZero (l : k) := ⟨hlk⟩
  haveI : Fact l.Prime := ⟨hl⟩
  rcases a with _ | a
  · obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (l ^ 1)
    refine ⟨y, ?_, hy⟩
    have h1 : ζ = 1 := by simpa using hζ
    rw [h1]; simpa using hy.pow_eq_one
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ζ hl.pos
    refine ⟨y, hy, ?_⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · intro h
      have : ζ ^ l ^ a = 1 := by
        rw [← hy, ← pow_mul, ← pow_succ']; exact h
      have := hζ.pow_eq_one_iff_dvd (l ^ a) |>.1 this
      exact absurd (Nat.le_of_dvd (pow_pos hl.pos _) this)
        (by rw [not_le]; exact Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self a))
    · rw [pow_succ', pow_mul, hy]; exact hζ.pow_eq_one

theorem exists_compatible_primitive_roots {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) : ∃ z : ℕ → k, twRoots k l z := by
  let f : (a : ℕ) → {ζ : k // IsPrimitiveRoot ζ (l ^ a)} := fun a =>
    Nat.rec ⟨1, by simpa using IsPrimitiveRoot.one⟩
      (fun a ζ => ⟨Classical.choose (exists_primitiveRoot_succ_pow_eq hl hlk a ζ.1 ζ.2),
        (Classical.choose_spec (exists_primitiveRoot_succ_pow_eq hl hlk a ζ.1 ζ.2)).2⟩) a
  refine ⟨fun a => (f a).1, fun a => ⟨(f a).2, ?_⟩⟩
  exact (Classical.choose_spec (exists_primitiveRoot_succ_pow_eq hl hlk a (f a).1 (f a).2)).1


theorem twHypS_insert {k L : Type} [Field k] [Field L] [Algebra k L] {S : Set (HPlace k L)}
    {x : HPlace k L} (hx : x ∉ S) (h : twHypS S) : twHypS (insert x S) := by
  refine ⟨h.1.insert x, fun g hg => ?_⟩
  have := h.2 g hg
  rw [Set.ncard_insert_of_notMem hx h.1]; push_cast; linarith

theorem mem_valuationSubring_of_isAlgebraic₂ {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsAlgebraic L E]
    (W : ValuationSubring E) (hW : ∀ y : L, algebraMap L E y ∈ W) (a : E) : a ∈ W := by
  let f : L →+* W := (algebraMap L E).codRestrict W.toSubring hW
  letI : Algebra L W := f.toAlgebra
  haveI : IsScalarTower L W E := IsScalarTower.of_algebraMap_eq (fun y => rfl)
  have h1 : IsIntegral L a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have h2 : IsIntegral W a := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 h2
  rw [← hy]; exact y.2

def towerPlaceBelow₃ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra.IsAlgebraic L A] {l : ℕ} {S : Set (HPlace k L)} (W : towerPlace k L A l S) : HPlace k L :=
  ⟨W.1.comap (algebraMap L _), fun c => W.2.2 c, fun h => W.2.1 (by
    haveI : Algebra.IsAlgebraic L (twT k L A l S) :=
      inferInstance
    ext a
    refine ⟨fun _ => ValuationSubring.mem_top a, fun _ => mem_valuationSubring_of_isAlgebraic₂ W.1 (fun y => by
      have : y ∈ (⊤ : ValuationSubring L) := ValuationSubring.mem_top y
      rw [← h] at this; exact this) a⟩)⟩

end G
end PadicSections

end
