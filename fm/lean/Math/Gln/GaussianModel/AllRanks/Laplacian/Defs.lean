import Gln.GaussianModel.AllRanks.Laplacian.IntegralBounds
import Gln.GaussianModel.AllRanks.Laplacian.CompactifiedGroup

noncomputable section
namespace Grand.Laplace
open Set Filter Topology

structure Stage extends Space where
  V : Type
  [torGroup : AddCommGroup V]
  [torTop : TopologicalSpace V]
  [torTopGroup : IsTopologicalAddGroup V]
  [torCompact : LocallyCompactSpace V]
  [torCountable : FirstCountableTopology V]
  tor : V →+ A
  continuous_tor : Continuous fun u => shift (tor u) zero
  [measurable : MeasurableSpace X]
  [borel : BorelSpace X]
  W : CappedLatticeSystems X
  [paths : W.ClosedPaths]
  respects_shift (a) : W.Respects (shift a)
  respects_scale (k) : W.Respects (scale k)
  separates {x y} : x ≠ y → ∃ u : W.Weight, u x ≠ u y
  c : ℕ → C(X, ℝ)
  c_nonneg (k x) : 0 ≤ c k x
  c_mono : Monotone c
  c_deg : ∃ d, ∀ k, ∃ u : W.Weight, u.deg ≤ d ∧ u.fn = c k
  c_le : ∃ K, IsCompact K ∧ ∀ U ∈ 𝓝ˢ ((fun u => shift (tor u) zero) '' K), ∃ C, ∀ k, ∀ x ∉ U, c k x ≤ C

attribute [instance] Stage.torGroup Stage.torTop Stage.torTopGroup Stage.torCompact Stage.torCountable Stage.measurable Stage.borel Stage.paths

structure Stage.Weil (Ω : Stage) (K : Set Ω.V) (ε : ℝ) where
  sys : Ω.W.Sys →₀ NNReal
  degree_le : Ω.W.degree sys ≤ 1 + ε
  w : Ω.A → ℕ → Ω.W.Weight
  w_sys (b k) : (w b k).sys = sys
  nonneg (b k x) : 0 ≤ w b k x
  mono (b x) : Monotone (w b · x)
  bounded (k) : ∃ C, ∀ b x, w b k x ≤ C
  trap (t : ℝ) : ∀ᶠ k in atTop, ∀ b, 1 ≤ (w b k).trap {x | t ≤ w b k x}
  stable {B U} : Ω.Bounded B → U ∈ 𝓝ˢ ((fun u => Ω.pt (Ω.tor u)) '' K) → ∀ᶠ j in atTop, ∀ b ∈ B, ∀ k, ∀ x ∉ U, w b k (b +ᵥ x) ≤ w b j (b +ᵥ x)
  tame {B} : Ω.Bounded B → ∃ C > 0, ∀ t, ∀ᶠ j in atTop, ∀ b ∈ B, ∀ k x, w b k (b +ᵥ x) - w b j (b +ᵥ x) ≤ C * max (Ω.c k x - t) 0
  ultra {B} : Ω.Bounded B → ∃ C > 0, ∀ t, ∀ᶠ j in atTop, ∀ r, ∃ l, ∀ b ∈ B, ∀ b' ∈ B, ∀ k (a : Ω.A) (x : Ω.X),
    min (min (w b k (b +ᵥ x) - w b j (b +ᵥ x)) (w b' k (b' +ᵥ a +ᵥ x) - w b' j (b' +ᵥ a +ᵥ x))) r ≤ C * max (Ω.c l (Ω.pt a) - t) 0
  top : ℕ → Ω.W.Weight
  top_sys (k) : (top k).sys = sys
  eventually_one_le_top_superlevel (t : ℝ) : ∀ᶠ k in atTop, 1 ≤ (top k).trap {x | t ≤ top k x}
  top_le {U} : U ∈ 𝓝 Ω.inf → ∃ C, ∀ k, ∀ x ∉ U, top k x ≤ C

structure Setting extends Stage where
  weil {K ε} : K ∈ 𝓝 0 → 0 < ε → Nonempty (toStage.Weil K ε)

end Grand.Laplace
