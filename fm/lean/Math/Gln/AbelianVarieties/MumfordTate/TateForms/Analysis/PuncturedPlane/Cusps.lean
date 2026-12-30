import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.FramesJetOperators
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.RiemannSurfaces.CuspedSurface
import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.CocompactAction

open Matrix Topology Filter Complex Metric Polynomial
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ} {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F]

abbrev Cusped.G (Δ : Cusped K n) := FundamentalGroup (Pl Δ.S) Δ.x
def HolomorphicAtOnCover (f : UniversalCover₂ x → ℂ) (y : UniversalCover₂ x) : Prop := ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, f y' = g y'.1.1
def qq (S : Finset ℂ) (z : ℂ) : ℂ := ∏ s ∈ S, (z - s)
def ell (Δ : Cusped K n) (g : Δ.G) : ℝ := Real.log ((2 + ∑ i, ∑ k, (|Δ.ρ g i k| + |Δ.ρ g⁻¹ i k|) : ℤ) : ℝ)

structure Geo (Δ : Cusped K n) where
  Sf : V.Pu.Surf Δ.G (UniversalCover₂ Δ.x) 0
  X0 : ∀ y, Sf.X 0 y = 1
  X1 : ∀ y, Sf.X 1 y = y.1.1 - Δ.x.1
  hol : ∀ d f y, Sf.HolAt d f y ↔ HolomorphicAtOnCover f y
  lifts : ∀ s, ∃ r : ℝ, 0 < r ∧ ((∃ a ∈ Δ.S, Lifts (Sf.κ s) fun q => a + r * q) ∨ Lifts (Sf.κ s) fun q => r / q)
  low : ∀ Z : Set ℂ, IsCompact Z → (∀ s ∈ Δ.S, s ∉ Z) → ∃ H, ∀ y, y.1.1 ∈ Z → Sf.ht y ≤ H
  zero : ∃ (s : Sf.σ) (H : ℝ), 0 ≤ H ∧ ∀ w, Sf.κ s w = Δ.κ (w + H * I)
structure Tile (Δ : Cusped K n) extends Geo Δ where
  π : UniversalCover₂ Δ.x → Δ.G
  eqv : ∀ g y, π (g • y) = g * π y
  fin : ∀ Z, IsCompact Z → (π '' Z).Finite
  slow : ∃ C : ℝ, ∀ s w w', 1 ≤ w.im → 1 ≤ w'.im → ell Δ ((π (Sf.κ s w))⁻¹ * π (Sf.κ s w')) ≤ C * (1 + √|(w - w').re|)
  mod : ∀ f, Mod f → ∃ (e : ℕ) (c : ℝ), ∀ y, π y = 1 → ‖qq Δ.S y.1.1 ^ e * f y‖ ≤ c * (1 + ‖y.1.1‖) ^ (e * (Δ.S.card + 1))
  cusp : ∃ r > 0, ∀ y : UniversalCover₂ Δ.x, ‖y.1.1‖ < r → ∃ w, 0 < w.im ∧ y = π y • Δ.κ w
structure Tile.Sec (T : Tile Δ) (U : Set ℂ) (t : ℝ) (D : ℕ) (B : ℝ) (s : UniversalCover₂ Δ.x → ℂ) : Prop where
  hol : ∀ y, y.1.1 ∈ U → HolomorphicAtOnCover s y
  inv : ∀ g y, Δ.ρ g = 1 → s (g • y) = s y
  le : ∀ y, y.1.1 ∈ U → ‖s y‖ ≤ B * (1 + ‖y.1.1‖) ^ D * Real.exp (-t * ell Δ (T.π y))
namespace Frame
variable (Fr : Frame Δ F)
def term (e : ℕ) (s : UniversalCover₂ Δ.x → ℂ) (y : UniversalCover₂ Δ.x) (h : Δ.G ⧸ Δ.ρ.ker) : Matrix F F ℂ :=
  (qq Δ.S y.1.1 ^ e * s (h.out⁻¹ • y)) • (Fr.A (h.out⁻¹ • y))⁻¹
def Rep (e : ℕ) (s : UniversalCover₂ Δ.x → ℂ) (p : Matrix F F ℂ[X]) : Prop := ∀ y, HasSum (Fr.term e s y) (p.map (eval y.1.1))
structure Sums (T : Tile Δ) (e e' : ℕ) (t₀ : ℝ) : Prop where
  loc : ∀ U t D B s, IsOpen U → t₀ ≤ t → T.Sec U t D B s → ∃ p : ℂ → Matrix F F ℂ,
    (∀ a b, AnalyticOnNhd ℂ (fun z => p z a b) U) ∧ ∀ y, y.1.1 ∈ U → HasSum (Fr.term e s y) (p y.1.1)
  pol : ∀ t D B s, t₀ ≤ t → T.Sec Set.univ t D B s → ∃ p, Fr.Rep e s p ∧ ∀ a b, (p a b).natDegree ≤ D + e'
def tA : Matrix F F (PowerSeries ℂ) := .of fun a b => tay fun y => Fr.A y a b
def fl (p : Matrix F F ℂ[X]) : Matrix F F (PowerSeries ℂ) := Fr.tA * p.map fun f => (taylor Δ.x.1 f : PowerSeries ℂ)
end Frame
def Tile.CousinProperty (T : Tile Δ) (c : ℝ) (m₀ : ℕ) : Prop := ∀ (a : ℂ) (r : ℝ), 0 < r → (∀ s ∈ Δ.S, s ∈ closedBall a r → s = a) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≥ m₀, ∀ (t : ℝ) (D D' : ℕ) (B : ℝ) s, 0 ≤ t → t ≤ c * m → 0 ≤ B → T.Sec (ball a r) t D B s →
    ∃ s' α B', T.Sec Set.univ t (D' + m) (B * Real.exp (C * (D + D' + m + 1))) s' ∧ T.Sec (ball a r) t 0 B' α ∧
      ∀ y, y.1.1 ∈ ball a r → s y - s' y = (y.1.1 - a) ^ D' * α y

def chain (l : List (ℂ × ℕ)) (M : ℕ) (p : ℂ[X]) : ℂ[X] := l.foldl (fun p a => p %ₘ (X - C a.1) ^ (a.2 * M)) p
def zi (x : ℂ) (e : ℕ) : PowerSeries ℂ := ((PowerSeries.C x + PowerSeries.X) ^ e)⁻¹
def cc (x : ℂ) (e : ℕ) (l : List (ℂ × ℕ)) (D M m j : ℕ) : Matrix (Fin m) (Fin m) ℂ := fun a b =>
  PowerSeries.coeff a (zi x e * (taylor x (chain l M ((X ^ j * (X - C x) ^ (b : ℕ)) %ₘ X ^ D)) : ℂ[X]))
def jets (m : ℕ) (v : F → PowerSeries ℂ) : F × Fin m → ℂ := fun p => PowerSeries.coeff p.2 (v p.1)
def Along (Δ : Cusped K n) (γ : Δ.G) (l : List (ℂ × ℕ)) (d : ℕ) : Prop := ∃ (Z : Set (UniversalCover₂ Δ.x)) (C : ℝ), IsCompact Z ∧ 0 ≤ C ∧
  ∀ (G : UniversalCover₂ Δ.x → ℂ) (f : PowerSeries ℂ) (B : ℝ) (M j : ℕ), Hol G → (∀ w, 0 < w.im → At f (Δ.κ w).1.1 (G (γ • Δ.κ w))) →
    (∀ y ∈ Z, ‖G y‖ ≤ B) → ‖(taylor Δ.x.1 (chain l M (f.trunc (d * M)))).coeff j - PowerSeries.coeff j (tay G)‖ ≤
      B * Real.exp (C * (j + 1) - M)

end MumfordTateTateForms.Q
