import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.GroupsToCurves

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.L0 (Qb)

def NewFormsPassToComplexPadic : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime]
    [Algebra K ℂ_[q]] (j : K →+* Qb q) (G : Type) [Group G] [Fintype G] (S : CurveWithActionReduction K q G) (g N : ℕ) (u : G → ℤ),
  S.Ok j g u N → Bir S.XC (NewRegularForms S.aC u N) ∧
    (Submodule.span ℂ_[q] (S.ι '' NewRegularForms S.a u N) : Set S.XC.F) = NewRegularForms S.aC u N ∧
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm ℂ_[q] (NewRegularForms S.aC u N) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm K (NewRegularForms S.a u N)
def IsoOverLineOfTwistedActionsComparison : Prop := SecAuxiliaryStatement → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime]
    [Algebra K ℂ_[q]] (j : K →+* Qb q) (G : Type) [Group G] [Fintype G] (S S' : CurveWithActionReduction K q G) (g N : ℕ) (u : G → ℤ)
    (m : ℕ) (z : Fin (m + 2) → K) (w : Fin (m + 2) → S.X.F) (w' : Fin (m + 2) → S'.X.F)
    (A : S.XC.F →ₗ[ℂ_[q]] S'.XC.F), Idem u N → S.Ok j g u N → S'.Ok j g u N → Gal S.X S.a → Gal S'.X S'.a →
  Rts S.X z w → Rts S'.X z w' → (∀ (s : G) (c : Fin (m + 2)), ∃ ζ : K,
    S.a s (w c) = algebraMap K S.X.F ζ * w c ∧ S'.a s (w' c) = algebraMap K S'.X.F ζ * w' c) →
  Scn (NewRegularForms S.aC u N) (NewRegularForms S'.aC u N) A → (∀ (s : G), ∀ f ∈ NewRegularForms S.aC u N, A (formPullbackCoefficient (S.aC s) f) = formPullbackCoefficient (S'.aC s) (A f)) →
  ∃ β : S.X.F ≃ₐ[RatFunc K] S'.X.F, ∀ (s : G) (f : S.X.F), β (S.a s f) = S'.a s (β f)

end AbsoluteGrothendieck.CurvePicardCorrespondences
