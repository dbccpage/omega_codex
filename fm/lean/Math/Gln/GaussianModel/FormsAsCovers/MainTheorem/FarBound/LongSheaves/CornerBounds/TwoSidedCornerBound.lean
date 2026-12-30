import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.OneSidedCornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.SecondAveraging

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open Filter Topology Main Joint Fibres GaussianFoundations GaussianFoundations.Laurent
open _root_.FormsAsCovers.Summit.Far.Short hiding PointGeometry HasWays HasWaysAtPoints
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open Wild.Base (surface Fn)
open Lift (huge)
open Transport (cost)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ k₁ k₂ N' n : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ : Rig w s} {pick : Pick w}
  {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)} (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) (W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)) (U : Line.Widths ι d₀ d)
  {H₀ : (convex P₀).Convex} {H : (convex P).Convex} (L : Line.Levels x.R.along.lines H₀ H) (l : Filter I) {N : I → Diagonal.Native X} (M : ∀ i, (N i).Limit) (Y₀ Z₀ : ∀ i, (N i).Sub)
  (K : ∀ i, (M i).host.Sub) (L₀ : I → Line.Levels x.R.along.lines H₀ H) (depth : ℕ) (wall width : I → ℕ) {C₁ C₂ a tilt : ℝ} {G' : ℝ≥0}

variable (k₁ k₂ C₁ C₂ G' a tilt) in
def Joins (A : ℝ) : Prop := ∀ ⦃v ε : ℝ⦄ ⦃m θ : ℝ≥0⦄, (∀ s ∈ [tilt, -tilt], letI θ := Wide.cornerTestConstant U.z k₂ G' * θ
  s * v ≤ ε + oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ * θ + |huge d * (|s| * a)| * (huge d * (cost d 1 * ((d + 1) * (↑(m + θ) + (Wide.growth U.z + fee U.z) * θ))))) →
    |v| ≤ huge d ^ 2 * cost d 1 * (d + 1) * a * m + A * θ + ε / tilt

variable {x W U L l M Y₀ Z₀ K L₀ depth wall width} [Algebra ℚ (Fn x.S.upon.base)] {cell} {T : x.R.Thin cell} {t : ℚ} {p : 0 < t} {β : Type} [Fintype β] [DecidableEq β]
  {list : Option β → Subquotient₃.Terms X₀ X} {σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1}

theorem Joins.twoSided_corner_bound {A μ : ℝ} {ε m e : ℝ≥0} (both : Joins k₁ k₂ U C₁ C₂ a tilt G' A) (counts : Counts U k₁ k₂ N' C₁ C₂ G') (pos : 0 < tilt) (μ0 : 0 < μ) (share : μ ≤ σ.b.n * ‖σ.b.e‖)
    {ray : Line.Ray U.N (Line.centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) (σ.frame x.R.le_enlargedDegrees (x.R.largeFlow p) (flowing_self x))} {host : Diagonal.MatrixSequenceModule X} {Y Z Z'}
    {L₀ : Line.Levels x.R.along.lines H₀ H} {wall} (late : L₀.Late U.z n) (rel : ∀ b, (Y : Subquotient₃.Block β → host.Sub) (.rel b) = Z)
    (each : ∀ u ∈ [tilt, -tilt], IsSided k₁ k₂ n W C₁ C₂ a u G' T ray host Y Z' L₀ wall (tilt * (μ * ε)) (Wide.share (π := x.R.along.toLined) σ * ε)) (le : ε ≤ e) (small : m / 2 ^ n ≤ e) :
    Slow.RoundingsHaveBoundedTest x.R U k₂ L n T p σ ray.row host Y Z Z' L₀ (fun χ => (4 ^ n) ^ Fintype.card ι * |W.test wall H χ|) (huge d ^ 2 * cost d 1 * (d + 1) * a) (A + 1) m e := by
  intro rule M₀ M₁ V _ _ S₀ S₁ finds first one fair second two 𝒰 F Q _ error round fine
  have rounded := rounded_low (f := x.R.along.toProduct) (late := late) (big := counts.big) (j := k₂ + 1) (𝒱 := ⟨F.S⟩) round (by have := counts.range k₂ (by simp); omega)
  have key := both fun u k => each u k (S₀ := S₀) (S₁ := S₁) (𝒲 := ⟨F.S⟩) (ζ := e) (η := e) (m := m) (θ := Wide.share (π := x.R.along.toLined) σ * e) rel finds first fair second
    (fun _ _ a => ⟨one a, two a⟩) F.J F.rank_map late counts.big rounded (Short.along_of_has (f := x.R.along.toProduct) round.has)
    ⟨le_rfl, le_rfl, mul_le_mul_of_nonneg_left fine (NNReal.coe_nonneg _), (mul_div_assoc ..).trans_le (mul_le_mul' le_rfl small)⟩ (mul_le_mul' le_rfl le)
  replace share : μ ≤ Wide.share (π := x.R.along.toLined) σ := share
  generalize Wide.share (π := x.R.along.toLined) σ = κ at key share
  rw [abs_mul, abs_mul, NNReal.abs_eq, abs_of_pos (a := ((4 : ℝ) ^ n) ^ Fintype.card ι) (by positivity), mul_div_cancel_left₀ _ pos.ne', NNReal.coe_mul, NNReal.coe_mul] at key
  exact le_of_mul_le_mul_left (by dsimp only; linarith only [key, mul_le_mul share (NNReal.coe_le_coe.2 le) ε.coe_nonneg κ.coe_nonneg]) (μ0.trans_le share)

end FormsAsCovers.Summit.Far.End
