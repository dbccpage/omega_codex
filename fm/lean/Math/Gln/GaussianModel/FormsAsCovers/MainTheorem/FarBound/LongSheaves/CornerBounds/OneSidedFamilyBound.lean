import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.OneSidedCornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.FiltrationHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.FrameScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.FamilyHypotheses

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

variable {x W U L l M Y₀ Z₀ K L₀ depth wall width} [Algebra ℚ (Fn x.S.upon.base)] {cell} {T : x.R.Thin cell} {t : ℚ} {p : 0 < t} {β : Type} [Fintype β] [DecidableEq β]
  {list : Option β → Subquotient₃.Terms X₀ X} {σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1}
  {st : Stairs x.T (torusOf x.A) x.S.upon.base d} {D₀} {y : Long.Supply (ℓ := x.R.along.toLined) st σ (T.flowed p) (x.S.link ⊤) D₀ l M} {rest : y.Rest} {size : ℝ≥0}

namespace Delivers
variable (h : Delivers x W Y₀ Z₀ K L₀ depth wall width rest size) {O} (fits : σ.Fits (f := x.R.along.toLined) O)
include h fits

theorem isServed : IsServed (Y := x.S.upon.base) (f := x.R.along.toProduct) (π := x.R.along.toLined) (K := T.kernel) (L := L) (U := U) (s := σ) (fl := x.R.largeFlow p) (u := x.R.le_enlargedDegrees)
    (u' := flowing_self x) (σ := x.S.scripted p σ (flowing_self x)) (T := x.T) (size := size) rest L₀ where
  based := x.S.isWide p T
  spans := have nonneg {D} (m : D ∈ x.R.map.base.cone) : 0 ≤ D := (x.R.mem_cone.1 m).2
    have : IsDirectedOrder x.R.map.base.cone := ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (a := a.1) (nonneg b.2), le_add_of_nonneg_left (a := b.1) (nonneg a.2)⟩⟩
    ⟨atTop_neBot, _, x.R.flow_over_base.spans⟩
  fits := ⟨_, fits⟩
  hom := ⟨x.R.along.onFlat.comp (lowHom X₀.self), fun _ => rfl⟩
  acts i := acts_true T p σ (M i)
  slow := h.2.1
  bounded := h.2.2.1
  scalar i _ v ψ := ⟨_, ((torusOf x.A).map x.S.upon.toHom).embed_central ψ,
    Double.isScalar_true (𝓢 := (T.flowed p).scene (M i).host) p σ v (acts_true T p σ (M i)) (((torusOf x.A).map x.S.upon.toHom).fixed ψ) (x.S.upon.small ψ ψ.2)⟩
  low := h.2.2.2.2.2.2.1

theorem sided (counts : Counts U k₁ k₂ N' C₁ C₂ G') (wide : U.IsWide) (card : (ρ.lineTestList pick).length = Fintype.card ι) (none : L.kill = ∅) {c E R B ε} (sets : x.Sets pick L U c a tilt)
    (tops : Far.Steady.HasTopClasses W x.T x.S.blank.ord H E R B) (signs : 0 ≤ E ∧ 0 < B) (above : IsConvex ((R / 2) • L.h.1 - W.U.1))
    (light : huge d * (|tilt| * (B * cost d 1 * cost d 2) + |huge d * (|tilt| * a)| * huge d) ≤ 1 ∧
      ∀ n : ℕ, huge d * (|tilt * (4 ^ n) ^ (ρ.lineTestList pick).length| * (B / (4 ^ n) ^ Fintype.card ι * cost d 1) + |huge d * (|tilt| * a)| * huge d) ≤ 1)
    (late : L.Late U.z n) (lower : ∀ᶠ i in l, IsLower U.z L W x.T x.S.blank.ord n (B * cost d 1 * cost d 2) (L₀ i) depth (wall i) (width i))
    (ray : Line.Ray U.N (Line.centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) (σ.frame x.R.le_enlargedDegrees (x.R.largeFlow p) (flowing_self x))) (row : ∀ j : ℤ, |j| ≤ U.N → (ray.row j).1 = j + U.N)
    (ne : (σ.frame x.R.le_enlargedDegrees (x.R.largeFlow p) (flowing_self x)).act (ray.row 1) (ray.row 1) 1 ≠ 0)
    (accurate : IsAccurate (Y := x.S.upon.base) (π := x.R.along.toLined) (torusOf x.A) d H (Lift.Worlds.projections (B := Fin 3 × Bool)) (x.R.largeFlow p).back (UltraPower.diag tripleUltrafilter) U.M
      (Line.PrimeToPointPath.bound d) σ Lift.first (ray.const (Fin 3 × Bool) U.M U.z (Lift.coefficient d)) (1 + size) ε) {least} (pos : 0 < least) :
    ∀ᶠ i in l, IsSided k₁ k₂ n W C₁ C₂ a tilt G' T ray (M i).host (rest.blocks i) (y.Z' i) (L₀ i) (wall i) ε least := by
  have := x.S.isHard
  obtain ⟨part, part0, power, side⟩ := h.2.2.2.2.1
  have served := isServed h fits
  have set := sets p σ (flowing_self x) ray row ne (x.R.isTrue_ultraPower_diag σ) st h.1.1
  have key := set.eventually_corner (K := T.kernel) (W := W) (rest := rest) (L₀ := L₀) (i₀ := n) (depth := depth) (wall := wall) (width := width) (R := R) (least := least) counts card
    (mul_pos (mul_pos signs.2 (Transport.cost_twist_constant_pos d 1)) (Transport.cost_twist_constant_pos d 2)) ⟨rfl, light.1⟩ accurate served late.slope
  unfold IsSided
  refine key (fun _ _ k => (x.S.pulled p T ⊤ L.fits k).imp_right (·.1.1)) ((lower.and (side.and h.2.2.2.2.2.1)).mono fun i k => ⟨k.1, k.2.1.2.1, k.2.1.2.2, times_le.2 fun _ m => ?_⟩) ?_ pos
  · obtain ⟨ψ, rfl, le⟩ := of_mem_widths set.grounded m
    rw [RingHom.comp_apply, QuaternionForms.moveHom_apply, Wide.move_central (Subtype.prop _)]; exact k.2.2 ψ le
  exact eventually_topClassFitsWindow (Y := x.S.upon.base) (f := x.R.along.toProduct) (π := x.R.along.toLined) (K := T.kernel) (L := L) (U := U) (σ := x.S.scripted p σ (flowing_self x)) (T := x.T)
    (st := st) tops signs.1 wide.big above (h.1.2.and (L.eventually_bound_of_no_annihilator U.z none)) light.2 h.2.2.2.1 part0 (side.mono fun _ => And.left)

end FormsAsCovers.Summit.Far.End.Delivers
