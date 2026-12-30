import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.CornerTestGeneral
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PathExistence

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

def lowHom (Y : X₀.Over) : Fn Y →ₒ Y.flat.Fn where
  toRingHom := Wild.Base.low Y
  map_smul' g := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => by
    rw [UltraPower.smul_mk, Wild.Base.low_mk, Wild.Base.low_mk]; exact (congrArg mk₃ (funext fun q => map_smul Y.embed g (a q))).trans (smul_mk₃ g _).symm
  norm_map' := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => by
    rw [Wild.Base.low_mk]; exact tendsto_nhds_unique (tendsto_mk₃ _) ((UltraPower.tendsto_rank tripleUltrafilter a).congr fun _ => (Y.embed.rank_map _).symm)

theorem exists_const (M) {n} {μ : ℝ} (pos : 0 < μ) : ∃ a > 0, ∃ b, ∀ {V : Type} [Fintype V] {deg : V → _} {F : x.R.enlargedDegrees.Frame _} (ρ : Line.Ray n deg (L.fits.mid L.h) (X := X₀) F),
    μ ≤ ‖F.act (ρ.row 1) (ρ.row 1) 1‖ → ρ.const (Fin 3 × Bool) M U.z (Lift.coefficient d) ∈ Set.Icc a b := by
  have : 0 < (Lift.numbers d).C := lt_of_lt_of_le (by simp) (Lift.numbers d).big.1
  refine ⟨(Fintype.card (Fin 3 × Bool) * (((1 : ℕ) / (8 * (U.z.M : ℕ)) : ℝ) ^ Fintype.card ι * μ) / (100 * (Lift.numbers d).C)).toNNReal, Real.toNNReal_pos.2 (by positivity),
    (max (∑ j ∈ .Ico 1 M, |Lift.coefficient d j| * ((j / (8 * (U.z.M : ℕ)) : ℝ) ^ Fintype.card ι * 1))
      (Fintype.card (Fin 3 × Bool) * (((1 : ℕ) / (8 * (U.z.M : ℕ)) : ℝ) ^ Fintype.card ι * 1) / (100 * (Lift.numbers d).C))).toNNReal,
    fun ρ le => ⟨Real.toNNReal_mono (le_max_of_le_right ?_), Real.toNNReal_mono ?_⟩⟩ <;> unfold Line.Ray.limit <;> gcongr
  all_goals first | exact le | exact le_abs_self _ | exact rank_le_one _

theorem flowing_self (c) : ∃ (d : ℕ) (s : (UltraPower X₀.F tripleUltrafilter)ˣ), ∀ y ∈ x.R.enlargedDegrees.sec c, s.1 * y ∈ x.R.enlargedDegrees.sec d := ⟨c, 1, fun y m => Set.mem_of_eq_of_mem (one_mul y) m⟩

variable {x W U L l M Y₀ Z₀ K L₀ depth wall width} [Algebra ℚ (Fn x.S.upon.base)] {cell} {T : x.R.Thin cell} {t : ℚ} {p : 0 < t} {β : Type} [Fintype β] [DecidableEq β]
  {list : Option β → Subquotient₃.Terms X₀ X} {σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1}

variable (T p σ) in
theorem acts_true {A : Diagonal.Native X} (M : A.Limit) (y) :
    M.w ((x.S.link ⊤).j (QuaternionForms.move (σ.b.g⁻¹ : Site ≃ Site).toEmbedding ((x.R.largeFlow p).back y))) = σ.b.base ((T.flowed p).scene M.host) y :=
  σ.regroup_back (f := x.R.along.toLined) (𝓢 := (T.flowed p).scene M.host) (φ := M.w.comp (x.S.link ⊤).j) (congrArg M.w <| (x.S.agrees p T ⊤).acts ·) y

variable (W T k₁ k₂ C₁ C₂ G' n a tilt) in
def IsSided (ray : Line.Ray U.N (Line.centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) (σ.frame x.R.le_enlargedDegrees (x.R.largeFlow p) (flowing_self x))) (A : Diagonal.MatrixSequenceModule X) (Y : Subquotient₃.Block β → A.Sub)
    (Z' : A.Sub) (L₀ : Line.Levels x.R.along.lines H₀ H) (wall : ℕ) (ε : ℝ) (least : ℝ≥0) : Prop :=
  OnCorners (Y := x.S.upon.base) (f := x.R.along.toProduct) (π := x.R.along.toLined) (K := T.kernel) (L := L) (U := U) (s := σ) (fl := x.R.largeFlow p) (u := x.R.le_enlargedDegrees) (u' := flowing_self x)
    ray W n k₂ ((T.flowed p).scene A) Y Z' L₀ wall fun v m θ => least ≤ θ → letI θ := Wide.cornerTestConstant U.z k₂ G' * θ
      tilt * v ≤ ε + oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ * θ + |huge d * (|tilt| * a)| * (huge d * (cost d 1 * ((d + 1) * (↑(m + θ) + (Wide.growth U.z + fee U.z) * θ))))

end FormsAsCovers.Summit.Far.End
