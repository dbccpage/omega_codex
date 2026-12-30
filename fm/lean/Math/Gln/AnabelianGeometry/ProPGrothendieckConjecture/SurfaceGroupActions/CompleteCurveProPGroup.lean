import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField (PadicAlgCl p) Ω} (h : Ge M →* Q)
def IsCompleteCurveProPGroup : Prop := Cv M ∅ ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M ∅ p
def HodgeTateWeightZeroPart (O : Subgroup Q) : Submodule ℂ_[p] (O → ℂ_[p]) := Submodule.span _ {ψ | Continuous ψ ∧ (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ ∃ S : Finset Ω, ∀ s : Ω ≃ₐ[ℚ_[p]] Ω, (∀ x ∈ S, s x = x) →
  ∀ σ : ℂ_[p] →+* ℂ_[p], Continuous σ → (∀ x y : PadicAlgCl p, s (algebraMap _ Ω x) = algebraMap _ Ω y → σ x = y) →
    ∀ (u v : Ge M) (a b : O), (∀ x, v.1 (s x) = s (u.1 x)) → h u = a → h v = b → ψ b = σ (ψ a)}
end
def ForAllPadicCurveGroupSettings (T : ℕ → ℕ → Prop → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (g : ℕ) (a b : Fin g → Q) (M M' : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* Q) (h' : Ge M' →* Q),
    p ≠ 2 → IsProPSurfaceGroup p a b → IsCompleteCurveProPGroup p h → IsCompleteCurveProPGroup p h' → T p g (∀ O : OpenSubgroup Q, HodgeTateWeightZeroPart p h O = HodgeTateWeightZeroPart p h' O)
      (∃ θ : Ω ≃ₐ[PadicAlgCl p] Ω, (∀ x, θ x ∈ M ↔ x ∈ M') ∧ ∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → h u = h' u')
def GeometricIsomorphismCriterion : Prop := ForAllPadicCurveGroupSettings fun _ _ f i => f ↔ i
def GeometricIsomorphismExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → (¬ ForAllPadicCurveGroupSettings fun p g _ i => p = q → g = r → ¬ i) ∧ ¬ ForAllPadicCurveGroupSettings fun p g _ i => p = q → g = r → i
end ProPGrothendieck.SurfaceActionLimitTower
