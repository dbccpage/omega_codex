import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
def SubPadicCurveFibres : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K →
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    IsCompleteCurveGroup₂ p π → ∀ m : Ideal (integralClosure R Ω), m.IsMaximal → HasPotentiallyCompleteFibre p j π m
end ProPGrothendieck.SurfaceActionLimitTower
