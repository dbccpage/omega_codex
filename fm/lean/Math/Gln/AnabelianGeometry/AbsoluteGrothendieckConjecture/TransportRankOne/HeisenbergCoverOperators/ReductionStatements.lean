import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def heisenbergOperatorConditions {g h h' R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (β0 : (Fin h' → ℤ_[p]) → G.CC) (q : ℕ)
    (T : Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (δ : Fin R → PowerSeries G.CC)
    (C C' : Fin h → Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (cm : Fin h → Fin h → G.CC) : Prop :=
  (∀ i j n, PowerSeries.coeff n (T i j) ∈ G.FF) ∧ (∀ i n, PowerSeries.coeff n (δ i) ∈ G.FF) ∧
  T.map PowerSeries.constantCoeff * T.map PowerSeries.constantCoeff = T.map PowerSeries.constantCoeff ∧
  (∀ i, C i * C' i = 1 ∧ C' i * C i = 1 ∧ Matrix.vecMul δ (C i) = δ ∧
    (∀ r r', Hol β0 (C i r r') ∧ Hol β0 (C' i r r') ∧ ∀ n, PowerSeries.coeff n (C i r r') ∈ G.FF) ∧
    (∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T ((C i).mulVec w) =
      (C i).mulVec (ThetaConnection T w - (PowerSeries.C (β (Pi.single i 1)) * PowerSeries.X) • w)) ∧
    ∃ m, C i ^ q = es (- (q : G.CC) * β (Pi.single i 1)) • (1 : Matrix (Fin R) (Fin R) _) - Matrix.vecMulVec m δ) ∧
  ∀ i l, l < i → ∃ m, C i * C l = (PowerSeries.C (cm i l) : PowerSeries G.CC) • (C l * C i) - Matrix.vecMulVec m δ

def heisenbergCoverOperatorsExist : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∀ (k' : ℕ) (M' : Mod X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B),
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

theorem pull_q {X : Ctx p} {M M' : Mod X} (z : Pt M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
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
