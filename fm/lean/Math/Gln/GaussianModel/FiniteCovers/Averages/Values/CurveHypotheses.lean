import Gln.GaussianModel.FiniteCovers.Averages.Values.Defs
import Gln.GaussianModel.FiniteCovers.Cells.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z Z' : Flow}

structure FineIn (Q : Class L) (q : Onto Z Z') (j : ℕ) (m : Z → L.SubspaceFlag) : Prop extends FineOn q j m where
  mem (ζ) : (m ζ).In (Q ·)

theorem FineOn.fineIn {q : Onto Z Z'} {j} {m : Z → L.SubspaceFlag} (h : FineOn q j m) : FineIn Neutral q j m := ⟨h, h.neutral⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

def TranslatesOver (Q : Class L) (C : Motives.Curve D Z) : Prop := ∀ u : Z, ∃ (P : Class L) (φ : PartialRankEmbedding P L), (∀ X : L.Sub Unit, Q X → P X ∧ φ X = X) ∧
  ∀ (w : ℕ) ψ, IsOpenProfile ψ → mass ψ < w → P (C.K w ψ) ∧ φ (C.K w ψ) = C.K w (Z.shift u ψ)

structure IsCurveOf (T : Frobenius D Z) (q : Onto Z Z') (Q : Class L) (C : FullCurve D Z') : Prop where
  sharp : C.Sharp
  frob (ω) : C.frob ω = q (T.θ ω)
  isPart (p U) : MeasurableSet U → IsPart D p {v | C.frob (p, v) ∈ U}
  translates (g) : TranslatesOver Q (C.moved g).toCurve
  noDiffusion : ∃ ι, HasNoDiffusionPart C.energy ι

end FiniteCoverTheory
