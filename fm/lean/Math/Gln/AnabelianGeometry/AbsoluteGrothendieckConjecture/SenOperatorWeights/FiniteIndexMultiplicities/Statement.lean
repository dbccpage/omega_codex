import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MultiplicityLeSubgroupMultiplicity : Prop := ∀ (X : AbsoluteGrothendieck.T0.Ctx p) (M M' : AbsoluteGrothendieck.T0.Mod X) (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (c' : Fin g → Fin M'.h → ℂ_[p]) (μ : ℝ), M.IsPt c Fin.elim0 Fin.elim0 → M'.V ≤ M.V →
    (∀ k, ∀ v ∈ M'.V, form (c' k) (M'.ab v) = form (c k) (M.ab v)) → 0 < μ →
    (∀ v ∈ M.V, ‖(M.ln G c).β 0 (M.ab v)‖ ≤ μ → v ∈ M'.V) →
    (∃ r, (M.ln G c).Good μ r) → (∃ r, (M'.ln G c').Good μ r) →
    ∀ x, (M.ln G c).mul μ x ≤ (M'.ln G c').mul μ x

def holomorphicCosetDecomposition : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] (io : ℂ_[p] →+* CC) (h h' : ℕ) (β : Fin 1 → (Fin h → ℤ_[p]) → CC)
    (β' : Fin 1 → (Fin h' → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (Q : Finset (Fin h → ℤ_[p])),
    (∀ x, ‖io x‖ = ‖x‖) →
    (∀ a, β 0 a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β 0 (Pi.single l 1)) →
    (∀ a, β' 0 a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β' 0 (Pi.single l 1)) →
    Gen β r → (∀ a', ∃ a, β' 0 a' = β 0 a) →
    (∀ a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → ∃ a', β 0 a = β' 0 a') →
    (∀ a, ∃ q ∈ Q, ∃ a', β 0 a = β 0 q + β' 0 a') →
    (∀ q ∈ Q, ∀ q' ∈ Q, ∀ a', β 0 q = β 0 q' + β' 0 a' → q = q') →
    ∃ pr : (Fin h → ℤ_[p]) → PS 0 CC →+ PS 0 CC,
      (∀ q ∈ Q, ∀ f K, HLe β r f K → HLe β' r (pr q f) K) ∧
      (∀ f ∈ HolomorphicFunctions β r, f = ∑ q ∈ Q, ex (fun i => β i q) * pr q f) ∧
      (∀ q ∈ Q, ∀ f ∈ HolomorphicFunctions β r, ∀ u ∈ HolomorphicFunctions β' r, pr q (u * f) = u * pr q f) ∧
      ∀ u : (Fin h → ℤ_[p]) → PS 0 CC, (∀ q ∈ Q, u q ∈ HolomorphicFunctions β' r) →
        ∑ q ∈ Q, ex (fun i => β i q) * u q = 0 → ∀ q ∈ Q, u q = 0

end
end AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
