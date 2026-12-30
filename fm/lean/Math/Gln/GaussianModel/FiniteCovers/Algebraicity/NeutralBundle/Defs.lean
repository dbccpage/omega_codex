import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Reductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.SquareRules
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.LocalTerms
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (ReductionLE)
open GaussianFoundations.Integers (placesOver)
open Host FiniteCoverTheory.Flags MeasureTheory
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W]

def Lies (𝒟 : PrimeDivisors W Nat.Primes) (S : Finset ℕ) (Y X : W.Sub Unit) (d : ℝ) : Prop :=
  ∃ (s : Finset Nat.Primes) (Δ : Nat.Primes → ℝ) (E : Nat.Primes → Set W.Place),
    d ≤ ∑ p ∈ s, Δ p * (placesOver 𝒟 p).real (E p) ∧ ∀ p ∈ s, p.val ∉ S ∧ 0 < Δ p ∧ MeasurableSet (E p) ∧
      ∀ᵐ ω ∂placesOver 𝒟 p, ω ∈ E p → ReductionLE ω (Δ p * 𝒟.ord p ω) Y X

variable (W) in
class Terms {𝒟 : outParam (PrimeDivisors W Nat.Primes)} {G : outParam Type} (K : outParam (Cells 𝒟 G)) where
  [averages : Averages G K.Split (W.Sub Unit)]
  height_eq (y : GaussianFoundations.Flag (W.Sub Unit)) : height y = ∫⁻ t, extendedHeight (y t)
  neutral_iff {y : GaussianFoundations.Flag (W.Sub Unit)} : Neutral y ↔ ∀ t, extendedHeight (y t) = 0
  J_layers (v : ℕ × G) (y m : GaussianFoundations.Flag (W.Sub Unit)) :
    Integrable (fun t : ℝ => J v (GaussianFoundations.Flag.ind (y t)) m - if t ≤ 0 then GaussianFoundations.Flag.mean m else 0) ∧
    J v y m = ∫ t : ℝ, J v (GaussianFoundations.Flag.ind (y t)) m - if t ≤ 0 then GaussianFoundations.Flag.mean m else 0
  J_mono (v : ℕ × G) {X Y : W.Sub Unit} {m m' : GaussianFoundations.Flag (W.Sub Unit)} : X ≤ Y → m ≤ m' →
    J v (GaussianFoundations.Flag.ind X) m' - J v (GaussianFoundations.Flag.ind X) m ≤ J v (GaussianFoundations.Flag.ind Y) m' - J v (GaussianFoundations.Flag.ind Y) m
  J_full {p : Nat.Primes} {γ : G} {X : W.Sub Unit} {m : GaussianFoundations.Flag (W.Sub Unit)} : 0 ≤ m → Capped m →
    (∀ Δ > 0, ∀ᵐ ω ∂placesOver 𝒟 p, (K.Split p → K.cell p ω = γ) → ReductionLE ω (Δ * 𝒟.ord p ω) (DFunLike.coe (F := GaussianFoundations.Flag _) m Δ) X) →
    GaussianFoundations.Flag.mean m ≤ J (p.val, γ) (GaussianFoundations.Flag.ind X) m
  J_le {v : ℕ × G} (y : GaussianFoundations.Flag (W.Sub Unit)) {m : GaussianFoundations.Flag (W.Sub Unit)} {ε : ℝ} : v.1.Prime → Neutral m → 0 < ε →
    ∃ ω : W.Place, J v y m ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y (fibreAt ω).red) (GaussianFoundations.Flag.map m (fibreAt ω).red) + ε
  J_emb {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (v : ℕ × G) (y m : GaussianFoundations.Flag (W.Sub Unit)) : IsEmb φ → J v (GaussianFoundations.Flag.map y φ) (GaussianFoundations.Flag.map m φ) = J v y m
  J_cylinder {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {lo hi : W.Sub Unit} (v : ℕ × G) (Z : W.Sub Unit) (m m' : GaussianFoundations.Flag (W.Sub Unit)) :
    IsProd φ ψ → lo ≤ hi → J v (GaussianFoundations.Flag.ind (φ lo ⊔ φ hi ⊓ ψ Z)) (GaussianFoundations.Flag.map m φ + GaussianFoundations.Flag.map m' ψ) =
      (1 - GaussianFoundations.rk Z) * J v (GaussianFoundations.Flag.ind lo) m + GaussianFoundations.rk Z * J v (GaussianFoundations.Flag.ind hi) m + GaussianFoundations.rk lo * GaussianFoundations.Flag.mean m' + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * J v (GaussianFoundations.Flag.ind Z) m'
  J_prod {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (v : ℕ × G) (y m y' m' : GaussianFoundations.Flag (W.Sub Unit)) : IsProd φ ψ →
    J v (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map y' ψ) (GaussianFoundations.Flag.map m φ + GaussianFoundations.Flag.map m' ψ) = J v y m + J v y' m' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean m' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean m
  averageProd {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} : IsProd φ ψ → IsMarking K.Split C → IsMarking K.Split C' →
    av (fun v => (GaussianFoundations.Flag.map (C v) φ + GaussianFoundations.Flag.map (C' v) ψ)) = (GaussianFoundations.Flag.map (av C) φ + GaussianFoundations.Flag.map (av C') ψ)
  deg_lies {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit} {S : Finset ℕ} {d : ℝ} : IsMarking K.Split C →
    (∀ v : ℕ × G, v.1 ∉ S → C v = 0) → extendedHeight X ≠ ∞ → extendedHeight Y ≠ ∞ → Lies 𝒟 S Y X d →
    deg C (GaussianFoundations.Flag.ind X) + deg C (GaussianFoundations.Flag.ind Y) + d * GaussianFoundations.exc Y X ≤ deg C (GaussianFoundations.Flag.ind (X ⊓ Y)) + deg C (GaussianFoundations.Flag.ind (X ⊔ Y))
  deg_step {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (t : ℝ) : IsMarking K.Split C →
    extendedHeight ((av C) t) ≠ ∞ ∧ deg C (GaussianFoundations.Flag.ind ((av C) t)) = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind ((av C) t)) (av C)
  average_eq_average {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {w s m} : IsMarking K.Split C → (∀ v : ℕ × G, ¬v.1.Prime → C v = 0) → GaussianFoundations.Motives.Avg 𝒟 w s m →
    (∀ p : Nat.Primes, ∀ᵐ ω ∂placesOver 𝒟 p, (C (p, K.cell p ω)) = (s * w p) • m (p, ω)) →
    (av C) = s • GaussianFoundations.Motives.average 𝒟 w s m

attribute [instance_reducible, instance] Terms.averages

export Terms (height_eq neutral_iff J_layers J_mono J_full J_emb J_cylinder J_prod averageProd deg_lies deg_step average_eq_average J_le)

variable {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K]

theorem height_eq_val (y : GaussianFoundations.Flag (W.Sub Unit)) : height y = y.height := height_eq y

theorem height_indic (X : W.Sub Unit) : height (GaussianFoundations.Flag.ind X) = extendedHeight X := (height_eq_val _).trans (GaussianFoundations.Flag.height_ind X)

theorem neutral_iff_val {y : GaussianFoundations.Flag (W.Sub Unit)} : Neutral y ↔ y.In (GaussianFoundations.Neutral ·) :=
  neutral_iff.trans (forall_congr' fun _ => GaussianFoundations.Flag.eheight_eq_zero)

theorem lowerSemicontinuous_height : LowerSemicontinuous (height : GaussianFoundations.Flag (W.Sub Unit) → _) := by
  rw [funext (height_eq_val (W := W))]
  exact (@LowerSemicontinuous.comp _ _ _ GaussianFoundations.Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ _
    GaussianFoundations.Flag.lowerSemicontinuous_height (F.continuous_val (L := W.Sub Unit)) :)

end FiniteCoverTheory.DivisibilityMarkings.Av
