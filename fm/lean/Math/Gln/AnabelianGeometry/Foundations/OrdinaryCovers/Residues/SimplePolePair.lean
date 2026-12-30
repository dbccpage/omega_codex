import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

universe u

namespace PadicSections
namespace Z

open B V

def RResFormCut_Pair : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ P Q : HPlace E F, P ≠ Q →
    ∃ θ : KaehlerDifferential E F, G.IsIntForm θ ∧
      HasResDiv θ (Finsupp.single P 1 - Finsupp.single Q 1)

def RResFormCut_IntAdd : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ ω₁ ω₂ : KaehlerDifferential E F,
    G.IsIntForm ω₁ → G.IsIntForm ω₂ → G.IsIntForm (ω₁ + ω₂)

def RResFormCut_ResAdd : Prop :=
  ∀ (E : Type u) [Field E] (F : Type u) [Field F] [Algebra E F],
    IsAlgClosed E → CharZero E → IsFunField E F →
    ∀ (ω₁ ω₂ : KaehlerDifferential E F) (D₁ D₂ : HDiv E F),
    HasResDiv ω₁ D₁ → HasResDiv ω₂ D₂ → HasResDiv (ω₁ + ω₂) (D₁ + D₂)

def RResFormCut_Two : Prop :=
  ∀ (E : Type u) [Field E] (F : Type u) [Field F] [Algebra E F],
    IsAlgClosed E → IsFunField E F → ∃ P Q : HPlace E F, P ≠ Q


section Easy

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem RResFormCut_intNeg (G : GoodRed E O F Fb) {ω : KaehlerDifferential E F}
    (h : G.IsIntForm ω) : G.IsIntForm (-ω) := by
  obtain ⟨ωb, a, t', ha, ht', hd, rfl, -⟩ := h
  exact ⟨_, -a, t', G.A.neg_mem _ ha, ht', hd, (neg_smul a _).symm, rfl⟩

theorem RResFormCut_intZero (G : GoodRed E O F Fb) {ω : KaehlerDifferential E F}
    (h : G.IsIntForm ω) : G.IsIntForm 0 := by
  obtain ⟨ωb, a, t', -, ht', hd, -, -⟩ := h
  exact ⟨_, 0, t', G.A.zero_mem, ht', hd, (zero_smul _ _).symm, rfl⟩

theorem RResFormCut_resNeg {ω : KaehlerDifferential E F} {D : HDiv E F}
    (h : HasResDiv ω D) : HasResDiv (-ω) (-D) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun V hV => ?_⟩
  · intro V t ht
    obtain ⟨a, ha, hv⟩ := h1 V t ht
    refine ⟨-a, ?_, ?_⟩
    · rw [ha, neg_smul]
    · rw [Valuation.map_neg, Finsupp.support_neg]; exact hv
  · intro t a ht hdt heq
    have heq' : ω = (-a) • KaehlerDifferential.D E F t := by
      rw [neg_smul, ← heq, neg_neg]
    have := h2 V hV t (-a) ht hdt heq'
    have e : t * a - algebraMap E F (((-D) V : ℤ) : E) =
        -(t * (-a) - algebraMap E F ((D V : ℤ) : E)) := by
      simp only [Finsupp.neg_apply, Int.cast_neg, map_neg]; ring
    rw [e, Valuation.map_neg]; exact this

end Easy
