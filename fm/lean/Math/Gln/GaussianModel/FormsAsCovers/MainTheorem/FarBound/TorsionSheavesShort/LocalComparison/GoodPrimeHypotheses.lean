import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.NullRates

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open Filter Topology NumberField Lift RamanujanBound RamanujanBound.Axes
open Grand (HasField)
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {d n M : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero M] [Graph.IsGauss (Grand.Fld n)]
  (G : Tests.Hecke.Good n M) (pr : P → Graph.Pair n) {X : Summit.Model P d} {H : (convex P).Convex}

def AreNearFaintTests (F : Finset (Option ℝ)) (D : ℕ → Support (X.self.all.rich H)) (𝒦 : Set (RamanujanBound.Axes.Form (X.self.all.deg H)))
    (t : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H).Mod V.R → ℝ) (a : ℝ) : Prop := ∃ δ : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H).Mod V.R → ℝ,
  (∀ i V Q, (D i).Has Q → (∀ y ∈ 𝒦, Grand.GradedComplexes.Kills y (CategoryTheory.CategoryStruct.id Q.obj)) → |t i V Q - δ i V Q| ≤ a * Transport.size (D i).h Q) ∧
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, ∃ h, Vanishes (X.self.all.cox H) (D i) G pr F (family (D i) 0 fun _ => (D i).isTest_zero) (family (D i) (s • δ i) h)

def AreNearFaintTestsOn (F : Finset (Option ℝ)) (D : ℕ → Support (X.self.all.rich H)) (𝒦 : Set (RamanujanBound.Axes.Form (X.self.all.deg H))) (C : P → ℝ)
    (t : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H).Mod V.R → ℝ) (a : ℝ) : Prop := ∃ τ b, AreNearFaintTests G pr F D 𝒦 τ a ∧ ∀ i V,
  (∀ ⦃A B E⦄, IsExt A B E → (D i).Has A → (D i).Has B → (D i).Has E → τ i V B = τ i V A + τ i V E) ∧
    ∀ ⦃Q⦄, (D i).Has Q → |τ i V Q| ≤ b * Transport.size (D i).h Q ∧ (Scales.Lies C Q → τ i V Q = t i V Q)

end FormsAsCovers.Summit.Far.Wild
