import Gln.GaussianModel.FiniteCovers.Shadows.Grading.LatticeMarks

namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Ω : SubField L}

theorem Closure.specialise (h : Closure Ω) (Z : Flow) (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0,
    ∀ (P : Probe L Z) (m : Z → L.SubspaceFlag) (A X : L.SubspaceFlag), P.Over Ω → ddeg P.J ≤ C → SqMeasurable m → (∀ ζ, (m ζ).In (Neutral ·)) →
      (∀ ζ, (m ζ).MomentLE C) → A.height ≤ .ofReal δ → X.In (Ω ·) → d2 A X ≤ C →
        ∫ v, max (response v (order P.J v) (m (P.ζ v)) A - response v (order P.J v) (m (P.ζ v)) (shade Ω A)) 0 ∂P.μ ≤ ε :=
  (Grading.specialise h Z C pos).imp fun _ k => ⟨k.1, fun P m A _ o d s n f l x near => k.2 P m A o d s n f l ((d2_self_shade_le x).trans near)⟩

end FiniteCoverTheory.Shadows
