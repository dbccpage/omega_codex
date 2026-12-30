import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DisjointArcs
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DistantShifts

noncomputable section

namespace PadicSections
namespace G
namespace ArcPositionSeparation

theorem md {n : ℕ} {z e d k : ℤ} (hz : z ≡ e [ZMOD n]) (he : e = d + n * k) :
    z ≡ d [ZMOD n] := by
  rw [he] at hz
  refine hz.trans ?_
  unfold Int.ModEq
  rw [Int.add_mul_emod_self_left]

theorem far_out {z : ℤ} {a b C : ℕ} (h : ((C : ℕ) : ℤ) < |z|) (ha : a ≤ C) (hb : b ≤ C) :
    ¬ (-(b : ℤ) < z ∧ z < a) := by
  rintro ⟨h1, h2⟩
  rcases abs_cases z with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega

end ArcPositionSeparation

namespace DigitBackgroundSet

open KummerReductionSourceData

theorem pos_holds {K : Type} [Field K] : Pos (K := K) := by
  intro p X hS hF L B n₀
  obtain ⟨i1, hi1⟩ := FarPositionStep.far_step p X hS hF (L + B)
  refine ⟨i1 + n₀ + L + B + (X.J + X.J * (X.J * X.J)) * (L + B) + 1, fun i hi => ?_⟩
  have hin : i ≤ i.factorial := Nat.self_le_factorial i
  have hnpos : 0 < i.factorial := Nat.factorial_pos i
  have hcard : (X.J + X.J * (X.J * X.J)) * (L + B) < i.factorial := by
    have := hi
    generalize (X.J + X.J * (X.J * X.J)) * (L + B) = M at this ⊢
    omega
  have hM := hi
  generalize (X.J + X.J * (X.J * X.J)) * (L + B) = M at hM
  have hD := hi1 i (by omega)
  set n := i.factorial with hn
  have : NeZero n := ⟨Nat.factorial_ne_zero i⟩
  have hA : ∀ j, (X.la j n).val < n := fun j => ZMod.val_lt _
  obtain ⟨ta, hta, hgood⟩ := DisjointArcExistence.exists_good n L B
    (fun q : Fin X.J ⊕ (Fin X.J × Fin X.J × Fin X.J) => Sum.elim
      (fun j => ((X.la j n).val : ℤ))
      (fun t => ((X.la t.2.1 n).val : ℤ) - (X.la t.1 n).val + (X.la t.2.2 n).val) q)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact hcard)
  have hg1 : ∀ j (z : ℤ), z ≡ (ta : ℤ) + (X.la j n).val [ZMOD n] → ¬ (-(B : ℤ) < z ∧ z < L) :=
    fun j => hgood (Sum.inl j)
  have hg2 : ∀ j j' j'' (z : ℤ),
      z ≡ (ta : ℤ) + (((X.la j' n).val : ℤ) - (X.la j n).val + (X.la j'' n).val) [ZMOD n] →
      ¬ (-(B : ℤ) < z ∧ z < L) :=
    fun j j' j'' => hgood (Sum.inr (j, j', j''))
  have hs1 : ∀ j, ((n - (X.la j n).val : ℕ) : ℤ) = (n : ℤ) - (X.la j n).val := fun j => by
    rw [Nat.cast_sub (hA j).le]
  have hs2 : ∀ j j', ((ta + (X.la j' n).val + n - (X.la j n).val : ℕ) : ℤ) =
      (ta : ℤ) + (X.la j' n).val + n - (X.la j n).val := fun j j' => by
    rw [Nat.cast_sub (by have := hA j; omega)]; push_cast; ring
  refine ⟨by omega, ta, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_contra hlt
    push Not at hlt
    have hr := Nat.mod_lt (ta + (X.la j n).val) hnpos
    apply hg1 j ((((ta + (X.la j n).val) % n : ℕ) : ℤ) - n)
    · have h1 : ((((ta + (X.la j n).val) % n : ℕ) : ℤ)) ≡ ((ta + (X.la j n).val : ℕ) : ℤ) [ZMOD n] := by
        rw [Int.natCast_mod]; exact Int.mod_modEq _ _
      refine (h1.sub_right (n : ℤ)).trans ?_
      exact ArcPositionSeparation.md (Int.ModEq.refl _) (k := -1) (by push_cast; ring)
    · generalize (ta + (X.la j n).val) % n = r at hr hlt ⊢
      constructor <;> omega
  · intro j
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact hg1 j z (ArcPositionSeparation.md hz (k := 0) (by push_cast; ring))
  · intro j j' hjj
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact ArcPositionSeparation.far_out (hD j' j (Ne.symm hjj) z (ArcPositionSeparation.md hz (k := 0) (by push_cast; ring)))
      (by omega) (by omega)
  · intro j j' hjj
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact ArcPositionSeparation.far_out (hD j j' hjj z (ArcPositionSeparation.md hz (k := 0) (by rw [hs1, hs1]; ring)))
      (by omega) (by omega)
  · intro j
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact hg1 j z (ArcPositionSeparation.md hz (k := -1) (by rw [hs1]; ring))
  · intro j j' _ j''
    apply Disjoint.symm
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact hg2 j j' j'' z (ArcPositionSeparation.md hz (k := 0) (by rw [hs2, hs1]; ring))
  · intro j j' hjj
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact ArcPositionSeparation.far_out (hD j j' hjj z (ArcPositionSeparation.md hz (k := -1) (by rw [hs2]; ring)))
      (by omega) (by omega)
  · intro j' j1 j2 _ _ h12
    apply DisjointArcExistence.arc_disj
    intro z hz
    exact ArcPositionSeparation.far_out (hD j1 j2 h12 z (ArcPositionSeparation.md hz (k := 0) (by rw [hs2, hs2]; ring)))
      (by omega) (by omega)

end DigitBackgroundSet
end G
end PadicSections
