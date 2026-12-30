import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.ConcreteData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.WeightedRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology
open Summit.Transport (Dom IsAmple AreSmall cost)
open Covers (Cvx cvx freeCoverPerm)
open Join (height slower)
open Diagonal (IsLarge)
open Set (Icc Ioc)
open scoped Grand.Volume NNReal

variable {P I : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n]
  [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n} (D : Data X c)

def Data.HasReads (slack : ℝ) : Prop := ∀ R : ℕ, ∃ (N K : ℕ) (C : ℝ), 2 * (R + 1) + d + 1 ≤ N ∧ N + 3 ≤ K ∧ ∀ m a : ℝ, ∃ B > (0 : ℝ), ∀ ε > 0, ∃ δ ∈ Ioc (0 : ℝ) 8⁻¹, ∃ u > 0, ∀ᶠ ε₀ in 𝓝[>] 0,
  ∀ β ∈ (D.slowFactor slack).moves, ∃ cell ∈ 𝓝 1, ∀ l ∈ Ioc (0 : ℝ) (1 / 2), ∀ x > (0 : ℝ), ∃ ξ > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ H in Summit.Fibres.polars P,
  majorant ≤ H.1 → (∀ ρ ∈ β, SameDegrees H H ρ) → ∀ ⦃h : Deg H⦄, IsAmple (X.self.all.rich H) h → h.1 ∈ Icc majorant (m • majorant) →
  ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0, ∀ p : PolarisationChoice D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = y • h ∧ D.footed.IsInner p.Z →
  ∀ ⦃I : Type⦄ (S : Robustness.Scale I H), (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → D.IsFinite S p.Z → ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) →
  Summit.Transport.Deep D.slow S.l (B⁻¹ • S.t) S.𝒵 (fun i => fibre p + height S i • p.Z) 1 ∧ (∀ i, (slowLevel p S i).IsProper) ∧ ∀ᶠ η in 𝓝[>] 0,
  ∀ b : Covers.Numbers, b.K = K + d + 5 → b.T ≤ ξ → b.η = η → b.s ≤ 1 → cost d 1 * b.s ≤ 1 → cost d 1 * (cost d 1 * b.s) ≤ 1 → ∀ k, ∃ Φ : ℚ → Tolerance n Ω → Prop,
  (∀ a₀ : ℚ, 8 * (K * x) ≤ a₀ → ReachesTolerance N (Φ a₀)) ∧ ∀ (𝓑 : Heights N D b) (U V) ⦃scales T⦄ (W : Covering p scales b T k) (s top eq) ⦃Y : Level → X.Over⦄ (E : ∀ q, (Y q).Cx H),
    letI := D.hosts.consts; letI A := W.setting 𝓑 U V; letI Γ := W.course (S := S) 𝓑 U V s top eq
    (∃ o, ∀ q, W.z o q = z (s q)) → (∀ q g, Covers.In (b.range d) ((p.geometry scales W.half W.two).p q) g → Summit.Model.dim (W.M q true) g = (E q).obj.chi g) →
    (∃ (g : Level → Deg H) (x : ℝ), ∀ q, Cvx (g q - Γ.polar q) ∧ Summit.Transport.IsThick (E q) ∧ Summit.Transport.size (g q) (E q) ≤ x) →
    (∀ q g, Cvx g → Cvx (b.K • (p.geometry scales W.half W.two).p q - (g + l • p.R)) →
      Summit.Model.dim ((W.covers q).N true) g ≤ Summit.Model.reach ((W.covers q).N true) g (g + l • p.R) 1 + δ) →
    ∃ v σ, Tendsto (fun q => S.t (s q) (E q).obj.chi) levels (𝓝 (B * v)) ∧ Join.Reads levels Γ.level Γ.copier (fun q => (B⁻¹ • S.t) (s q)) σ ∧
      (∀ i, Ranks.IsRank levels (L := Γ.stage) N (σ i)) ∧ ∀ a₀ t, Φ a₀ t → (∀ x ∈ t.𝓛, ∀ y ∈ t.𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ 𝓑.𝓑) →
        WeighsForRank (A.input freeCoverPerm) (fun M => σ true fun q => (slower H D.same).res (M q)) (fun j M => Ranks.irr (L := Γ.stage) levels j fun q => (slower H D.same).res (M q)) R
          (fun j => j = true ∧ Inner.IsInner K δ a₀ levels (A.cover (W.isRun 𝓑 U V).window true)) (fun _ => v) cell u a₀ ε C t

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
