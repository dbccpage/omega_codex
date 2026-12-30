import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.FromGenerators

noncomputable section

open Classical

namespace PadicSections.G.RationalPointsOfForm

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def FPt {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (F' : Subfield C.F)
    (L' : Subfield k) (V : C.CurvePlace₂) : Prop :=
  (∃ t ∈ F', B.IsUnif V t) ∧
    ∀ f ∈ F', f ∈ V.1 → ∃ a ∈ L', V.1.valuation (f - algebraMap k C.F a) < 1

def Pts : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ (s₀ : ℕ) (S : Set C.CurvePlace₂), S.Infinite ∧
      ∀ V ∈ S, C.IsRationalPointOver (k0 k k Ω) V ∧ ∀ j, FPt C (F (j + s₀)) (Lpw p j L) V

def Gens : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
  ∀ (s₀ : ℕ) (S : Set C.CurvePlace₂), S.Infinite →
    (∀ V ∈ S, C.IsRationalPointOver (k0 k k Ω) V ∧ ∀ j, FPt C (F (j + s₀)) (Lpw p j L) V) →
    ∃ J : Finset C.F,
      Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) ∧
      ∀ x ∈ J, ∀ i, x ∈ F i

theorem gen_of (hP : Pts) (hG : Gens) : PadicSections.G.GeneratorsAndDependence.Gen := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm
  obtain ⟨s₀, S, hS, hSp⟩ := hP p k Ω hp hU C hC hg L hL hA F hF hFm
  exact hG p k Ω hp hU C hC hg L hL hA F hF hFm s₀ S hS hSp

theorem ue_of_pts_gens (hP : Pts) (hG : Gens) : CurveFormAuxiliaryB := PadicSections.G.FromGenerators.algebraic_dependence_of_generators (gen_of hP hG)

end PadicSections.G.RationalPointsOfForm
