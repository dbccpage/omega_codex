import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Statements

namespace AbsoluteGrothendieck.TM.HolonomyTower
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

def SingleLevelHolonomyConclusion (m K : ℕ) : Prop := ∀ (p : ℕ) (F Γ B Ω A : Type) [Group F] [Group Γ]
    [AddCommGroup B] [AddCommGroup A] [DistribMulAction Γ A] (V : ℕ → Subgroup F) (i : ℕ) (ζ : F → A)
    (A0 : AddSubgroup A) (N : ℕ → AddSubgroup B) (bk : ℕ → F → B) (mul : B → ℕ) (XX : Finset B)
    (tn : A → Ω → Ω) (ed : B → Ω → Prop) (ν : Set B → ℕ), p.Prime →
    (∀ k, V (k + 1) ≤ V k) → (V i).relIndex (V 0) ≠ 0 →
    (∀ v ∈ V 0, ∀ v' ∈ V 0, ζ (v * v') = ζ v + ζ v') → (∀ σ : Γ, ∀ v ∈ V 0, ∃ v' ∈ V 0, σ • ζ v = ζ v') →
    (∀ σ : Γ, ∀ a ∈ A0, σ • a ∈ A0) → (∀ a : A, ∃ n : ℕ, p ^ n • a ∈ A0) →
    (∀ k, k < i → N (k + 1) ≤ N k) → (∀ k, ∀ v ∈ V k, ∀ v' ∈ V k, bk k (v * v') = bk k v + bk k v') →
    (∀ k, k < i → ∀ v ∈ V (k + 1), bk (k + 1) v - bk k v ∈ N k) →
    (∀ k, k < i → ∀ v ∈ V k, bk k v ∈ N k → v ∈ V (k + 1)) →
    (∀ x x', x' - x ∈ N i → mul x' = mul x) → (∀ x ∈ XX, 0 < mul x) →
    (∀ x ∈ XX, ∀ x' ∈ XX, x' - x ∈ N i → x = x') → (∀ x, 0 < mul x → ∃ x0 ∈ XX, x - x0 ∈ N i) →
    ∑ x ∈ XX, mul x = m * (V i).relIndex (V 0) →
    (∀ y, tn 0 y = y) → (∀ a a' y, tn (a + a') y = tn a (tn a' y)) →
    (∀ x x' y, x' - x ∈ N i → ed x y → ed x' y) →
    (∀ x, ∃ Y : Finset Ω, Y.card ≤ mul x ∧ (∀ y, ed x y ↔ y ∈ Y) ∧ (0 < mul x → Y.Nonempty)) →
    (∀ x y, ∀ v ∈ V 0, ed x y → mul x ≤ m → tn (ζ v) y = y → ζ v ∈ A0) →
    (∀ S S', ClN (N i) ed S → ClN (N i) ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') →
    (∀ S, (∀ x ∈ S, mul x = 0) → ν S = 0) → ¬ p ∣ ν Set.univ →
    (∀ σ : Γ, ∃ τ ω, Gd (N i) mul ed tn ν (fun a => σ • a) τ ω) →
    (∀ k, k ≤ i → ∀ v ∈ V k, ∃ τ ω, Gd (N i) mul ed tn ν (fun a => a) τ ω ∧ (∀ x y, ed x y → ω y = tn (ζ v) y) ∧
      ∀ x, 0 < mul x → τ x - x + bk k v ∈ N k) →
    ∀ σ : Γ, ∀ v ∈ V 0, σ ^ K • ζ v - ζ v ∈ A0

theorem exists_singleLevelHolonomyConclusion (h : ClassOrbitHolonomy) (h' : InvariantBlockHolonomy) (m : ℕ) : ∃ K, 1 ≤ K ∧ SingleLevelHolonomyConclusion m K := h h' m

variable (p : ℕ) [Fact p.Prime]

def HolonomyAtOneLevel : Prop := LinePlaneAutomorphisms p → AbsoluteGrothendieck.TM.TwistedConjugationAction p → T0.ClassesStatement p → T0.SimpleObjectsUpToTwist p → ∀ (m K : ℕ), SingleLevelHolonomyConclusion m K →
    ∀ (X : AbsoluteGrothendieck.TM.Ctx p) (T : Tow X) (i : ℕ) (M : AbsoluteGrothendieck.TM.Mod X) (Λ : Lat T i M) (G : GaussField₂ p Λ.g) (n : ℕ → ℕ) (μ : ℕ → ℝ)
      (B m0 ε : ℝ) (r : Fin 2 → ℝ) (cnt : ℕ), Λ.HasBoundedPrimitives B → 0 < ε →
    (∀ k, k ≤ i → ∀ y ∈ T.W k, y ∉ T.W (k + 1) → ∃ l, Λ.lv l ≤ k ∧ m0 ≤ ‖Λ.C l y‖) →
    (∀ k, 0 < μ k) → (∀ k, μ (k + 1) ≤ μ k) → (∀ j k, j ≤ k → μ k < m0 * (p : ℝ) ^ (-(n j : ℤ))) →
    (∀ j k, k < j → B * (p : ℝ) ^ (-(n j : ℤ)) ≤ μ k) →
    (∀ k, k ≤ i → ∃ (g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin Λ.g) (ψ : G0.CC →+* G.CC), Sub G Λ.lv k G0 ι ψ ∧
      ∀ x, 0 < (M.ln G (pt Λ.lv Λ.c n i)).mul (μ i) x →
        ∃ κ, Near ((M.ln G (pt Λ.lv Λ.c n k)).β 0) (μ k) (ψ κ) x) →
    M.L1 → M.L2 T.b cnt → ¬ p ∣ cnt → M.n = m * (T.W i).relIndex (T.W 0) → (T.W i).relIndex (T.W 0) ≠ 0 →
    (M.at' G (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)]).Good (μ i) r → (∃ r0, (M.ln G (pt Λ.lv Λ.c n i)).Good (μ i) r0) →
    (∀ v ∈ T.V, ‖(T.b : ℂ_[p]) * T.ζ v‖ * r 1 ≤ μ i * r 0) →
    (∀ t : ℕ, 1 ≤ t → t ≤ m → ∀ v ∈ T.V, ∀ y ∈ T.W i,
      ‖(t : ℂ_[p]) * ((T.b : ℂ_[p]) * T.ζ v) + (T.b : ℂ_[p]) * T.ζ y‖ * r 1 ≤ 1 → ‖T.ζ v‖ ≤ ε) →
    ∀ σ ∈ T.H, ∀ v ∈ T.V, ‖T.ζ (X.ρ (σ ^ K) v) - T.ζ v‖ ≤ ε

end
end AbsoluteGrothendieck.TM.HolonomyTower
