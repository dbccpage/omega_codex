import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.AnalysisAtInfinity

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology NumberField Grand
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Tests.Flat (Label std)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P : Type} [Divisors P]

def Tames (κ : TheoryConstantsCost) (z W H F : P → ℝ) (θ : Tests.Poly P) (R ε : ℝ) : Prop := ∀ᶠ T in (whole P).rich, Fit κ T → R • T.H - H ∈ T.Nef →
  ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M → |T.op θ χ M| ≤ ε * (T.mass M + Near.slope T δ M z)

def IsHeight {Λ : Type} [PseudoMetricSpace Λ] (z W G : P → ℝ) (g : P → Λ) (Θ : Tests.Poly P) (Q : Λ → Tests.Poly P) : Prop :=
  ∀ κ, ∀ Δ ∈ (whole P).Div, 0 ≤ Δ → (∃ K : ℝ, Δ ≤ K • ((G - z) ⊔ 0)) → ∃ H, IsConvex H ∧ ∀ R ≥ 1, ∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ o, 0 < G o →
    ∀ F ∈ (whole P).Div, (∀ p, 0 < F p → 0 < G p → dist (g p) (g o) ≤ r) → Tames κ z W H F (X Δ * (Θ - X z * Q (g o))) R ε

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Graph.Pair n} {ε : ℝ}

def TubeFamily.HasHeight (A : TubeFamily N pr ε) : Prop := ∃ Q : Label n → MvPolynomial Bool ℝ, (∀ g, (Q g).IsHomogeneous (frank n - 2)) ∧
  (∀ d, ContDiffOn ℝ 2 (Q · |>.coeff d) (Metric.ball std ε)) ∧ ∀ (f : Near.Copy.Parts n A.δ) i, letI copy (x : Up P) : Near.Copy.Many n P A.j := (f.h i, down x)
    IsHeight (fun x => (pr (down x)).chain.z) (A.W ∘ down) ((A.patches f).G i ∘ down) (A.tubes.data.g ∘ copy) (rename (· ∘ down) ((A.patches f).Θ i))
      fun g => rename (fun b => (A.u (.inl b)).1 ∘ copy) (Q g)

end FormsAsCovers.Summit.Exact
