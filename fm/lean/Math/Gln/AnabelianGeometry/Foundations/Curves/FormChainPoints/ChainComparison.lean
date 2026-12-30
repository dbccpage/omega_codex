import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PointsOfForm

noncomputable section

open Classical

namespace PadicSections.G.SubfieldChainPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm

def ChainFormComparison : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    ∀ L : Subfield k, SL p L → ∀ (i j : ℕ) (Fi Fj : Subfield C.F), i ≤ j → IsFormOver₂ C (Lpw p i L) Fi →
      IsFormOver₂ C (Lpw p j L) Fj → Fj ≤ Fi →
        Subfield.closure ((Fj : Set C.F) ∪ (iF C (Lpw p i L) : Set C.F)) = Fi

def Core : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ (s : ℕ) (S : Set C.CurvePlace₂), S.Infinite ∧
      ∀ V ∈ S, C.IsRationalPointOver (k0 k k Ω) V ∧ ∀ i,
        FPt C (Subfield.closure ((F (i + s) : Set C.F) ∪ (iF C (Lpw p i L) : Set C.F))) (Lpw p i L) V

theorem chain_le {E : Type} [Field E] (F : ℕ → Subfield E) (hF : ∀ i, F (i + 1) ≤ F i) (i s : ℕ) :
    F (i + s) ≤ F i := by
  induction s with
  | zero => simp
  | succ s ih => exact le_trans (by rw [← Nat.add_assoc]; exact hF (i + s)) ih

theorem pts_of (hCH : ChainFormComparison) (hCo : Core) : Pts := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm
  obtain ⟨s, S, hS, hSp⟩ := hCo p k Ω hp hU C hC hg L hL hA F hF hFm
  refine ⟨0, S, hS, fun V hV => ⟨(hSp V hV).1, fun j => ?_⟩⟩
  have h := (hSp V hV).2 j
  rw [hCH p k Ω hp hU C hC L hL j (j + s) (F j) (F (j + s)) (Nat.le_add_right j s) (hFm j) (hFm (j + s))
    (chain_le F hF j s)] at h
  simpa using h

end PadicSections.G.SubfieldChainPoints
