import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Product

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory
open GaussianFoundations.Integers (PrimePlace placesOver)
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {x x' y y' : L.SubspaceFlag} {S : Set Site}

theorem response_add_add_bound {v : L.Place} (r : RegularPlace v) (a) (i : x.In (On S ·)) (j : y.In (On S ·)) (i' : x'.In (On Sᶜ ·)) (j' : y'.In (On Sᶜ ·)) :
    response v a (x + x') (y + y') = response v a x y + response v a x' y' + x'.mean * y.mean + x.mean * y'.mean := by
  have := r.midRampPairing_add_add a i i j i' i' j'
  simp only [midRampPairing_self] at this; linarith

theorem integral_response_le_pair_add_height (D : PrimeDivisors L Nat.Primes) (p) {Δ : ℝ} (d : 0 < Δ) (n : x.In (Neutral ·)) (f : y.height ≠ ∞) :
    ∫ v, response v (Δ * D.ord p v) x y ∂placesOver D p ≤ pair x y + y.height.toReal / Δ := by
  have h := avg_single (p := p) zero_le_one d (IsMarks.const (D := D) x)
  simpa [integral_loads_single, h.const_neutral n, markOrder] using integral_rampPairing_le h f

end FiniteCoverTheory
