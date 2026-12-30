import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ReductionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def heisenbergCoverOperatorsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∀ (k' : ℕ) (M' : ModAtEveryPrime X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B),
      k ≤ k' → M'.IsFull → M.IsModPowerKernel k' M'.V → (∀ a, ψ a ^ p ^ k = 1) → (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) →
      (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) →
      (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) →
      (∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = if i = i0 ∧ l = l0 then eps p k else 1) →
      (∀ w ∈ M'.V, M.ab w = π (M'.ab w)) →
      ∃ (R : ℕ) (T : Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)) (δ : Fin R → PowerSeries z.G.CC)
        (C C' : Fin M.h → Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)),
        heisenbergOperatorConditions p z.G z.β (fun a => z.β (π a)) (p ^ k') T δ C C'
          (fun i l => if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) ∧
        ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p (fun a => z.β (π a)) T δ x) = z.m x
variable {p}

theorem pull_q_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (a : M.B) :
    ∃ a', z.β (π a') = z.β (((p ^ k' : ℕ) : ℤ_[p]) • a) := by
  obtain ⟨-, -, -, hon, -⟩ := M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨w, hw, hwa⟩ := hon (((p ^ k' : ℕ) : ℤ_[p]) • a)
  have hw' : w ∈ M'.V := (hV w).2 ⟨hw, fun i => by
    rw [hwa, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _⟩
  exact ⟨M'.ab w, by rw [← hπ w hw', hwa]⟩

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
