import Gln.GaussianModel.FiniteCovers.Converse.NumberFieldTower
import Gln.GaussianModel.FiniteCovers.Probes.CellwiseFlags
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs

noncomputable section
namespace FiniteCoverTheory.Converse.Scene
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)
open GaussianFoundations.Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} (S : Scene L Z)

structure Fine (q : Onto Z Z') (j : ℕ) (H : Subgroup GalQ) (o : ℝ) (m : Z → L.SubspaceFlag) : Prop where
  marking : IsMarking j (log j) fun ζ => m (ζ * Z.real o)
  tame : Tame j H
  const (ζ) : (m ζ).In S.ConstW
  steady : S.T.Steady {u | dist (q u) 1 ≤ exp (-j)} H (exp (-√j)) m

structure IsGlobal (ε : ℝ) (V : L.SubspaceFlag) : Prop where
  out : ∃ R ≥ 1, V.LawSupportedIn (Icc (-R) R) ∧ ∀ τ, Bdl (V τ) ∧ ht (V τ) ≤ ε / R ^ 4 ∧
    ∀ φ, IsOpenProfile φ → (∀ z, φ z ≠ 0 → Z.pos z ∈ Ioo 0 1) → mass φ ≤ 1 / 2 → sh (S.c.kernel 1 φ) (V τ) ≤ rk (V τ) + ε / R ^ 4

def Contains (h a ε : ℝ) (V : L.SubspaceFlag) (Ξ : Z → L.SubspaceFlag) : Prop := ∀ (I : Type) (s : Finset I) (U : I → Set Z), (s : Set I).PairwiseDisjoint U →
  (∀ i ∈ s, IsOpen (U i) ∧ U i ⊆ Z.pos ⁻¹' Ioo 0 1 ∧ h * volume.real (U i) ≤ 1 / 2) →
    ∑ i ∈ s, volume.real (U i) * (a - pair (V.map (jet (S.c.kernel 1 (constIndicatorProfile h (U i))))) (cellFlag (S.c.kernel 1) (constIndicatorProfile h (U i)) Ξ)) ≤ ε

structure Splits (j : ℕ) (m : Fin 3 → Z → L.SubspaceFlag) (o t : Fin 3 → ℝ) (B h δ : ℝ) (Ξ : Z → L.SubspaceFlag) : Prop where
  marking (i) : IsMarking B 1 fun ζ => m i (ζ * Z.real (o i))
  far (i k) : log j ^ 2 ≤ o i + t i - t k
  same : t 2 = t 0
  one_le : 1 ≤ h
  strong : log j ^ 2 + log h ≤ -t 1
  cells : CellIn S.InGaussianSubspaces Ξ
  mean (z) : (Ξ z).mean = 0
  moment (z) : (Ξ z).MomentLE B
  sum : ∫ z in unitBand Z 0, d2 (S.T.avg (m 0) (t 0) z) (S.T.avg (m 1) (t 1) z + S.T.avg (m 2) (t 2) z) ≤ δ
  contains : ∫ z in unitBand Z 0, max (1 - pair (S.T.avg (m 1) (t 1) z) (Ξ z)) 0 ≤ δ
  apart (z) : ∃ (τ : Aut L) (U : Set Site), S.c.C (Aut.graph τ) ∧ On S.G.sites (Aut.graph τ) ∧ (τ • Ξ z).In (On U ·) ∧
    ∀ ζ, (τ • m 2 ζ).In (On Uᶜ ·)

class Laws : Prop where
  agree {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∀ ε > 0, ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H o m, S.Fine q j H o m → ∀ t ξ, log j ^ 2 ≤ ξ + o →
    ∀ p : Nat.Primes, j < p → ∫ z in unitBand Z ξ, ∫ v, flagDist v (S.D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v))
      (S.T.avg m t z) (S.T.avg m t (z * S.T.θ (p, v))) ∂placesOver S.D p ≤ ε
  alike {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ (H) (m : Fin 2 → Z → L.SubspaceFlag) (o t : Fin 2 → ℝ) (y : L.SubspaceFlag),
    (∀ i, S.Fine q j H (o i) (m i)) → y.In S.ConstW → ‖y‖ ≤ j → ∃ a b, ∀ ξ, (∀ i k, log j ^ 2 ≤ ξ + o i + t i - t k) →
      ∫ z in unitBand Z ξ, |pair (S.T.avg (m 0) (t 0) z + S.T.avg (m 1) (t 1) z) y - a| ≤ ε ∧
        ∫ z in unitBand Z ξ, |pair (S.T.avg (m 0) (t 0) z) (S.T.avg (m 1) (t 1) z) - b| ≤ ε
  thick {Z' : Flow} [Linear Z'] (q : Onto Z Z') (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ᶠ j : ℕ in atTop, ∃ t₀ ∈ Icc 0 (log j ^ 2), ∀ H m o t h Ξ,
    t 0 = t₀ → (∀ i, S.Fine q j H (o i) (m i)) → S.Splits j m o t B h δ Ξ → ∃ V, S.IsGlobal ε V ∧ S.Contains h 1 ε V Ξ ∧
      ∀ y : L.SubspaceFlag, y.In S.ConstW → ‖y‖ ≤ B → ∫ z in unitBand Z 0, ‖S.T.avg (m 0) (t 0) z + y‖ ≤ δ → ‖V + y‖ ≤ ε

end FiniteCoverTheory.Converse.Scene
