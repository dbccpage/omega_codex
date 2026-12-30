import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Readings.ReadingSpaces
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.LocalTerms
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags Av

def IsChartFlag (S : System) {Ω : Type} (y : S.Flag Ω) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid Ω) (c : ι → ℝ), IsChart q ∧ y = S.chart q c

structure Slices (S : System) where
  slice {Ω Ω' : Type} : S.Flag (Ω × Ω') → S.Flag Ω
  le_pair {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (x : S.Flag Ω) (y : S.Flag (Ω × Ω')) :
    GaussianFoundations.Flag.pair (S.oplus x 0) y ≤ GaussianFoundations.Flag.pair x (slice y)
  pair_self {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y : S.Flag (Ω × Ω')) :
    GaussianFoundations.Flag.pair (S.oplus (slice y) 0) y = ‖slice y‖ ^ 2
  slice_prod {Ω Ω' Γ Γ' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Γ] [Nonempty Γ] [Finite Γ']
      [Nonempty Γ'] (y : S.Flag (Ω × Ω')) (z : S.Flag (Γ × Γ')) :
    slice (S.move (.prodProdProdComm Ω Ω' Γ Γ') (S.oplus y z)) = S.oplus (slice y) (slice z)
  slice_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (x : S.Flag Ω) (y : S.Flag Ω') :
    slice (S.oplus x y) = GaussianFoundations.Flag.shift x (GaussianFoundations.Flag.mean y)
  slice_move {Ω Ω' Γ Γ' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (e : Ω ≃ Γ) (f : Ω' ≃ Γ')
      (y : S.Flag (Ω × Ω')) : slice (S.move (e.prodCongr f) y) = S.move e (slice y)
  dist_slice {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y z : S.Flag (Ω × Ω')) :
    dist (slice y) (slice z) ≤ dist y z
  len_slice {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y : S.Flag (Ω × Ω')) : GaussianFoundations.Flag.mean (slice y) = GaussianFoundations.Flag.mean y

structure Marked (G : Type) extends System where
  Split : ℕ → Prop
  [averages (Ω : Type) [Finite Ω] [Nonempty Ω] : Averages G Split (L Ω)]
  exact : toSpaces.Exact
  height_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (e : Ω ≃ Ω') (y : GaussianFoundations.Flag (L Ω)) :
    height (toSpaces.move e y) = height y
  height_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y : GaussianFoundations.Flag (L Ω)) (z : GaussianFoundations.Flag (L Ω')) :
    height (toSpaces.oplus y z) ≤ height y + height z
  neutral_chart {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ) : IsChart q →
    Neutral (chart q c)
  neutral_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (e : Ω ≃ Ω') {y : GaussianFoundations.Flag (L Ω)} :
    Neutral y → Neutral (toSpaces.move e y)
  neutral_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {y : GaussianFoundations.Flag (L Ω)} {z : GaussianFoundations.Flag (L Ω')} :
    Neutral y → Neutral z → Neutral (toSpaces.oplus y z)
  J_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (v : ℕ × G) (e : Ω ≃ Ω') (y m : GaussianFoundations.Flag (L Ω)) :
    J v (toSpaces.move e y) (toSpaces.move e m) = J v y m
  J_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (v : ℕ × G) (y m : GaussianFoundations.Flag (L Ω)) (y' m' : GaussianFoundations.Flag (L Ω')) :
    J v (toSpaces.oplus y y') (toSpaces.oplus m m') = J v y m + J v y' m' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean m' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean m
  average_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {C : ℕ × G → GaussianFoundations.Flag (L Ω)} {C' : ℕ × G → GaussianFoundations.Flag (L Ω')} :
    IsMarking Split C → IsMarking Split C' → av (fun v => toSpaces.oplus (C v) (C' v)) = toSpaces.oplus (av C) (av C')

attribute [instance] Marked.averages

structure Ground (G : Type) extends Marked G where
  slices : Slices toSystem
  height_slice {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y : GaussianFoundations.Flag (toMarked.L (Ω × Ω'))) :
    height (L := toMarked.L Ω) (slices.slice y) ≤ height y
  neutral_slice {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {y : GaussianFoundations.Flag (toMarked.L (Ω × Ω'))} :
    Neutral y → Neutral (L := toMarked.L Ω) (slices.slice y)

end FiniteCoverTheory.DivisibilityMarkings
