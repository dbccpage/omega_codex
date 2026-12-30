import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.OneSidedFamilyBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.TwoSidedCornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.CornerTilt

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open Filter Topology Main Joint Fibres GaussianFoundations GaussianFoundations.Laurent
open _root_.FormsAsCovers.Summit.Far.Short hiding PointGeometry HasWays HasWaysAtPoints Counts exists_const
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

variable (k₂ a) in
def HasFamilyTestBound (B A : ℝ) : Prop := ∀ ⦃n⦄, L.Late U.z n → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃N : I → Diagonal.Native X⦄ ⦃M : ∀ i, (N i).Limit⦄ ⦃Y₀ Z₀ K L₀ depth wall width⦄,
  (∀ᶠ i in l, IsLower U.z L W x.T x.S.blank.ord n B (L₀ i) depth (wall i) (width i)) → IsSupplied x W U L l M Y₀ Z₀ K L₀ depth wall width →
    Slow.HasCornerTestBound x.R U k₂ L n l M Y₀ Z₀ K L₀ (fun i χ => (4 ^ n) ^ Fintype.card ι * |W.test (wall i) H χ|) (huge d ^ 2 * cost d 1 * (d + 1) * a) A

variable {x W U L}

theorem exists_hasFamilyTestBound (counts : Counts U k₁ k₂ N' C₁ C₂ G') (wide : U.IsWide) (card : (ρ.lineTestList pick).length = Fintype.card ι) (none : L.kill = ∅) {c E R B} (pos : 0 < tilt) (a0 : 0 ≤ a)
    (tops : Far.Steady.HasTopClasses W x.T x.S.blank.ord H E R B) (signs : 0 ≤ E ∧ 0 < B) (above : IsConvex ((R / 2) • L.h.1 - W.U.1))
    (sets : ∀ t ∈ [tilt, -tilt], x.Sets pick L U c a t ∧ huge d * (|t| * (B * cost d 1 * cost d 2) + |huge d * (|t| * a)| * huge d) ≤ 1 ∧
      ∀ n : ℕ, huge d * (|t * (4 ^ n) ^ (ρ.lineTestList pick).length| * (B / (4 ^ n) ^ Fintype.card ι * cost d 1) + |huge d * (|t| * a)| * huge d) ≤ 1) :
    ∃ A, HasFamilyTestBound k₂ x W U L a (B * cost d 1 * cost d 2) A := by
  obtain ⟨A, both⟩ := exists_abs_le (U := U) (k₁ := k₁) (k₂ := k₂) (C₁ := C₁) (C₂ := C₂) (G' := G') pos a0
  refine ⟨A + 1, ?_⟩
  intro n late I l N M Y₀ Z₀ K L₀ depth wall width lower supplied cell T t p β _ _ list deg μ μ0 ε ε0
  have := x.S.isHard
  obtain ⟨_⟩ : Nonempty (Algebra ℚ (Fn x.S.upon.base)) := 
    ⟨((Grand.Variety.emb (Wild.Base.ConstantUltraPower x.S.upon.base) (Fn x.S.upon.base)).toRingHom.comp (algebraMap ℚ _)).toAlgebra' (Wild.Base.commute_rat _)⟩
  obtain ⟨⟨size, supplied⟩, c₀, c0, c₁, const⟩ := And.intro (supplied T p list deg) (exists_const x U L (n := U.N) U.M μ0)
  refine (eventually_exceeds (Y := x.S.upon.base) (π := x.R.along.toLined) (v := Lift.Worlds.projections (B := Fin 3 × Bool)) (part := Lift.first) (top := Line.PrimeToPointPath.bound d) (torusOf x.A) d H
    list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1 (x.R.largeFlow p).back (UltraPower.diag _) (by decide) wide.rounds.choose_spec.2 wide.rounds.choose_spec.1 ⟨U.far.1, U.far.2.1⟩
    le_bound c0 c₁ (1 + size) (mul_pos pos (mul_pos μ0 (NNReal.coe_pos.2 ε0)))).mono ?_
  rintro θ accurate σ O high ⟨degree, share, thick⟩ fits tied
  have g0 : 0 ≤ (L.fits.mid L.h).1 := fun _ => L.nonneg _; have cv : IsConvex (L.fits.mid L.h).1 := (L.fits.ample (Y := X₀.self) L.ample).nef
  obtain ⟨ray, row⟩ := x.R.exists_ray_of_fits p σ (flowing_self x) fits ⟨cv, g0⟩
    ⟨isConvex_congr (isConvex_smul cv _ (sub_nonneg.2 high)), sub_nonneg.1 ((smul_nonneg (sub_nonneg.2 high) g0).trans_eq (by module))⟩
  have large := (thick (0, ray.row 1)).trans (Short.le_norm_frame (f := x.R.along.toLined) σ x.R.le_enlargedDegrees (x.R.largeFlow p) (flowing_self x) (ray.row 1))
  obtain ⟨st, D₀, y, rest, h⟩ := supplied σ degree fits
  obtain ⟨V, deep, blocks⟩ := h.2.2.2.2.2.2.2.2
  have each (u) (m : u ∈ [tilt, -tilt]) := Delivers.sided h fits counts wide card none (sets u m).1 tops signs above (sets u m).2 late lower ray row (norm_pos_iff.1 (μ0.trans_le large))
    (accurate σ tied _ (const ray large)) (mul_pos (Wide.share_pos (π := x.R.along.toLined) σ) ε0)
  refine ⟨ray.row, rest.blocks, y.Z', V, row, deep, ((blocks.and h.2.2.2.2.2.2.2.1).and (lower.and ((eventually_all_finite [tilt, -tilt].finite_toSet).2 each))).mono fun i k => ⟨k.1.1, fun m e => ?_⟩⟩
  have key := Joins.twoSided_corner_bound (x := x) (L := L) (σ := σ) (m := m) (e := e) both counts pos μ0 share k.2.1.late (Y := rest.blocks i) k.1.2 k.2.2
  exact key

theorem exists_hasFamilyTestBound₂ {V} (counts : Counts U k₁ k₂ N' C₁ C₂ G') (wide : U.IsWide) (card : (ρ.lineTestList pick).length = Fintype.card ι)
    (a0 : 0 ≤ a) (cheap : ρ.HasLocalTestBound (goodPrime C.classes) pick V ∅ a ((16 : ℝ) • ·)) :
    ∃ guides, ∀ (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) [x.R.along.toProduct.IsPerfect] (W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)),
      (∃ A, ∀ p, W.Z (Global.middle x.R.along.toProduct p) ≤ A * (ρ.b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)) →
      ∀ᶠ H in polars P, ∀ {H₀} (L : Line.Levels x.R.along.lines H₀ H), L.kill = ∅ → IsConvex ((16 : ℝ) • L.h.1 - H.1) → IsConvex (H.1 - V) → IsConvex (L.h.1 - ρ.b.U) →
        (∃ R : ℝ, IsConvex (R • L.h.1 - W.U.1)) →
        ∀ norm, ∃ B ≥ norm, ∃ A, HasFamilyTestBound k₂ x W U L (exp s ^ (ρ.lineTestList pick).length * a) B A := by
  obtain ⟨guides, sets⟩ := Far.Steady.exists_sets (ι := ι) (X₀ := X₀) (turn := turn) (mid := mid) (φ := φ) a0 cheap
  refine ⟨guides, fun x _ W low => ?_⟩
  replace sets := sets x
  obtain ⟨E, tame⟩ := x.tame low
  choose B large tops using fun R m : ℕ => ((eventually_gt_atTop (m : ℝ)).and (Far.Steady.eventually_top W (ρ.areFat pick) (R + 1) (by simp))).exists
  filter_upwards [sets, eventually_countable_forall.2 fun R => eventually_countable_forall.2 fun m => tops R m x.T x.S.blank.unit x.leads.cuts tame] with H sets tops H₀ L none one two three ⟨R₀, mem⟩ norm
  obtain ⟨c, sets⟩ := sets L U wide none one two three
  obtain ⟨R, more⟩ := exists_nat_ge (2 * R₀)
  have above : IsConvex (((R + 1 : ℝ) / 2) • L.h.1 - W.U.1) := isConvex_congr (isConvex_add₂ mem (isConvex_smul (show IsConvex L.h.1 from L.ample.nef) ((R + 1) / 2 - R₀) (by linarith only [more])))
  have all := sets.and (((Continuous.tendsto' (f := fun t : ℝ => huge d * (|t| * (B R ⌈norm⌉₊ * cost d 1 * cost d 2) + |huge d * (|t| * (exp s ^ (ρ.lineTestList pick).length * a))| * huge d))
    (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos).and (Far.Steady.eventually_light W (B R ⌈norm⌉₊) (exp s ^ (ρ.lineTestList pick).length * a)))
  obtain ⟨tilt, pos, plus, minus⟩ := (all.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually all)).exists_gt
  have B0 := (Nat.cast_nonneg _).trans_lt (large R ⌈norm⌉₊)
  refine ⟨_, ?_, exists_hasFamilyTestBound counts wide card none pos (by positivity) (tops R ⌈norm⌉₊) ⟨by positivity, B0⟩ above (List.forall_mem_cons.2 ⟨plus, List.forall_mem_singleton.2 minus⟩)⟩
  rw [mul_assoc]
  exact ((Nat.le_ceil _).trans (large R _).le).trans (le_mul_of_one_le_right B0.le (one_le_mul_of_one_le_of_one_le (Transport.cost_one_le_constant ..) (Transport.cost_one_le_constant ..)))

end FormsAsCovers.Summit.Far.End
