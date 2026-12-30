import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
def HasPotentiallyCompleteFibre : Prop := ∃ k : IntermediateField K (algebraicClosure K Ω), FiniteDimensional K k ∧ IsCompleteCurveOuterAction p fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c =>
  ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹
end
def ForAllSubPadicSurfaceExtensions (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → Prop → Prop → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T g (Algebra.trdeg K F) (∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ HasPotentiallyCompleteFibre p j π m) (IsCompleteCurveGroup₂ p π)
def OneFibreCriterionSubPadic : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForAllSubPadicSurfaceExtensions p K fun _ _ o c => o → c
def SubPadicSurfaceExtensionExamples : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r d : ℕ), p ≠ 2 → IsSubPadic p K → 2 ≤ r → ¬ ForAllSubPadicSurfaceExtensions p K fun g t o _ => g = r → t = d → ¬ o
end ProPGrothendieck.SurfaceActionLimitTower
