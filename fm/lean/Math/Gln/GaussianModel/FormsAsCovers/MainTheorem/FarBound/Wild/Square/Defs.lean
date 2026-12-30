import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Set Diagonal Diagonal.Seeds Model

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Model P d) (X' : Model P' d')

abbrev moved (c : Change X.k X.F X'.k X'.F) : Model P d where
  k := X'.k
  F := X'.F
  E := X.E
  chart n := (X.chart n).map c
  val := X.val
  unit := X.unit
  mono l := (X.mono l).imp fun _ => .imp_left fun h => Summit.Chart.Maps.map (c := .id X.k X.F) h c
  weak := X.weak
  le_weak := X.le_weak
  dense := X.dense
  vol := X.vol
  vol_eq {n _} q := (((X.chart n).map c).vol_eq q).trans (((X.chart n).vol_eq q).symm.trans (X.vol_eq q))
  vol_near := X.vol_near

def mixed (L : Set X'.F) (N : ℕ × ℕ → Set X'.F) (E : P' → ℝ) : Set X'.self.Fn :=
  mk₂ '' {β | ∃ M, Tendsto M iteratedPairUltrafilter (X'.systems E) ∧ ∀ᶠ p in iteratedPairUltrafilter, M p ⊆ L ∧ β p ∈ Submodule.span X'.kᵐᵒᵖ (tens (M p) (N p))}

structure Half (π : (P → ℝ) →ₗ[ℝ] P' → ℝ) where
  change : Change X.k X.F X'.k X'.F
  B : Fibration (moved X X' change)
  square : B.Square
  point : ∃ (Ω : Type) (_ : Countable Ω) (𝒰 : Ultrafilter Ω) (φ : square.G →ₒ UltraPower X'.F 𝒰), ∀ a, φ (square.y a) = .diag 𝒰 a
  grows : B.Grows fun _ _ => True
  pull {D} : IsConvex D → IsConvex (π D)
  mono : Monotone π
  cone : PointedCone ℝ (P' → ℝ)
  convex {E} : E ∈ cone → IsConvex E
  box : π B.Z ∈ cone
  base (b : ℕ) : Tendsto (emb B.Ω (moved X X' change).F '' ·) (B.chart.variety.sections ((b : ℝ) • B.cube)) (X'.systems ((b : ℝ) • π B.Z))
  covers : ∃ D, IsConvex D ∧ ∃ E ∈ cone, majorant ≤ π D + E
  split {D} {ι : Type} [Finite ι] {E : ι → cone} {s : ι → X'.self.Fn} : IsConvex D → (∀ i, s i ∈ secs X' (π D + E i)) →
    ∃ (N : _) (l : X'.self.Fnˣ), Tendsto N iteratedPairUltrafilter ((moved X X' change).systems D) ∧ ∀ i, l * s i ∈ mixed X' (range (emb B.L (moved X X' change).F)) N (E i)

end FormsAsCovers.Summit.Far.Halves
