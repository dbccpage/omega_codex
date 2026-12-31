import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Graph FormsAsCovers.Summit.Cover NumberField Real Filter
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors units)
open GaussianFoundations.Ideles (Place DegOne)

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} {c : P → Chain n}
  {S : Finset (Place (Fld n))} {θ : Y → ℝ} {s : ℝ}

theorem of_thetas {G : Graphs Fr c} {x} (h : x ∈ thetas G) : Early (-1) x.1 ∧
    ∃ M > 0, ∀ j : ℤ, IsSized c (M * exp (-j)) M (x.2 j) ∧ ∀ p, IsFinite (c p) → G.order p (Y.shift (Y.real j) x.1) = x.2 j p := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨⟨continuous_const, zero_mem _, fun _ => rfl⟩, 1, one_pos, fun j => ⟨⟨zero_mem _, 0, zero_mem _, fun p => by
      have := (c p).z_nonneg; have := (c p).mirror.z_nonneg; simp; positivity⟩, fun p _ => map_zero (G.order p)⟩⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨a, M, p, h⟩, b, M', q, k⟩ := And.intro a b
    refine ⟨⟨a.1.add b.1, add_mem a.2 b.2, fun l => by simp [a.3 l, b.3 l]⟩, _, add_pos p q, fun j => ?_⟩
    obtain ⟨⟨⟨x, v, m, l⟩, e⟩, ⟨y, w, m', l'⟩, e'⟩ := And.intro (h j) (k j)
    exact ⟨⟨add_mem x y, _, add_mem m m', fun p => (abs_add_le ..).trans (by dsimp; linarith [l p, l' p])⟩, fun p f => (map_add (G.order p) ..).trans congr($(e p f) + $(e' p f))⟩
  | smul r _ _ a =>
    obtain ⟨a, M, p, h⟩ := a
    refine ⟨⟨a.1.const_smul r, Submodule.smul_mem _ r a.2, fun l => by simp [a.3 l]⟩, (|r| + 1) * M, by positivity, fun j => ?_⟩
    obtain ⟨⟨x, v, m, l⟩, e⟩ := h j
    exact ⟨⟨Submodule.smul_mem _ r x, _, Submodule.smul_mem _ (|r| + 1) m, fun p => (abs_mul ..).trans_le <|
      (mul_le_mul (lt_add_one |r|).le (l p) (abs_nonneg _) (by positivity)).trans_eq (by dsimp; ring)⟩, fun p f => (map_smul (G.order p) r _).trans congr(r * $(e p f))⟩

theorem mild_bounded (m : θ ∈ mild Y) : ∃ M > 0, ∀ y, |θ y| ≤ M := (exists_mild m).imp fun _ ⟨p, l⟩ =>
  ⟨p, fun y => (l y).trans (mul_le_of_le_one_right p.le (exp_le_one_iff.2 (by linarith [le_abs_self (Y.pos y), abs_nonneg (Y.pos y)])))⟩

theorem compact_of_near {r : ℝ} (h : ∀ y, θ y ≠ 0 → |Y.pos y - s| ≤ r) : HasCompactSupport θ := .intro (Period.isCompact_abs_pos_sub_le r s) fun y => Not.imp_symm (h y)

variable [NeZero n] [IsGauss (Fld n)] [RankOne n] {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {p : P}

theorem order_zero (h : Lies c τ) {F : ℝ → ℝ} {r} (a : Continuous F) (b : Continuous θ) (near : ∀ t, F t ≠ 0 → |t| ≤ r) (zero : ∀ t, graph (c p) t ≠ 0 → F (t + s) = 0) :
    τ p (fun y => F (s - Y.pos y) * θ y) = 0 := by
  have := Y.continuous_pos
  obtain ⟨M, le⟩ := (Period.isCompact_abs_pos_sub_le r s).exists_bound_of_continuousOn b.continuousOn
  refine abs_nonpos_iff.1 ((h.abs_le_of (ρ := fun t => |F (s - t)| * M) (mild_of_compact (by fun_prop) (compact_of_near fun y z => abs_sub_comm s _ ▸ near _ (left_ne_zero_of_mul z)))
    (by fun_prop) (fun y => ?_) le_rfl 0 fun t => ?_).trans_eq (mul_zero _))
  · obtain z | z := eq_or_ne (F (s - Y.pos y)) 0
    · simp [z]
    · grw [abs_mul, ← le y ((abs_sub_comm ..).trans_le (near _ z)), norm_eq_abs]
  obtain z | z := eq_or_ne (graph (c p) (-t)) 0
  · simp [z]
  · simp [neg_add_eq_sub t s ▸ zero _ z]

namespace NestedBandPair
variable (R : NestedBandPair c S)

variable (θ s) in
def profile (y : Y) : ℝ := R.ψ (s - Y.pos y) * ((θ y + exp (Y.pos y) / fdeg n) / 2)

variable (cont : Continuous θ) (small : ∀ y, |s - Y.pos y| ≤ 1 / 5 → |θ y| ≤ exp (Y.pos y) / fdeg n)
include cont small

omit [NeZero n] [IsGauss (Fld n)] [RankOne n] in
theorem window_profile : Period.Window (1 / 16) s (R.profile θ s) := by
  have := Y.continuous_pos; have := R.smooth.1.continuous
  have near (y) (z : R.profile θ s y ≠ 0) := (abs_sub_comm ..).trans_le (R.narrow (left_ne_zero_of_mul z))
  refine ⟨⟨fun y => ?_, by unfold profile; fun_prop, compact_of_near near⟩, fun z => (near _ z).trans_lt R.small⟩
  obtain z | z := eq_or_ne (R.ψ (s - Y.pos y)) 0
  · simp [profile, z]
  · exact mul_nonneg (R.nonneg.1 _) (by linarith [abs_le.1 (small y (by linarith [R.narrow z, R.small]))])

theorem blend_near (h : Lies c τ) (m : θ ∈ mild Y) {u : P → ℝ} (eq : ∀ p, IsFinite (c p) → τ p θ = u p) : ∃ k, ∀ 𝔭 ∉ S, ∀ p, 0 < Cover.leg c 𝔭 p → IsFinite (c p) →
    |blend (R.V s) (R.W s) u p - τ p (R.profile θ s)| ≤ k * Cover.special c 𝔭 p := by
  have := Y.continuous_pos; have cψ := R.smooth.1.continuous; have cβ := R.smooth.2.continuous
  have deg : (fdeg n : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  have nice {F : ℝ → ℝ} {f : Y → ℝ} {r} (a : Continuous F) (near : ∀ {t}, F t ≠ 0 → |t| ≤ r) (b : Continuous f) : (fun y => F (s - Y.pos y) * f y) ∈ mild Y :=
    mild_of_compact (by fun_prop) (compact_of_near fun y z => abs_sub_comm s _ ▸ near (left_ne_zero_of_mul z))
  have plain (p) {F : ℝ → ℝ} {r} (a : Continuous F) (near : ∀ {t}, F t ≠ 0 → |t| ≤ r) : τ p (fun y => F (s - Y.pos y) * (exp (Y.pos y) / fdeg n)) = band (c p) fun t => F (t + s) :=
    (h.plain p (W := fun t => F (s - t) * (exp t / fdeg n)) (by fun_prop) (nice a near (by fun_prop))).trans <| congrArg _ <| funext fun t => by
      rw [FormsAsCovers.Cover.GraphMeasures.turn, exp_neg, sub_neg_eq_add, add_comm]; field_simp
  obtain ⟨A, top⟩ := cψ.bounded_above_of_compact_support (.intro (isCompact_closedBall 0 R.η) fun _ => Not.imp_symm fun z => by simpa using R.narrow z)
  obtain ⟨k, pk, apart⟩ := ((eventually_ge_atTop 0).and (h.exists_min_le (s := s) (a := R.η) (b := 1 / 10) (nice (f := fun y => exp (Y.pos y) / fdeg n) cψ R.narrow (by fun_prop))
    (sub_mem m (nice cβ R.wide cont)) (by linarith [R.small]) (fun y z => abs_sub_comm s _ ▸ R.narrow (left_ne_zero_of_mul z))
    fun y z => not_lt.1 fun l => z (by simp [R.one ((abs_sub_comm ..).trans_le l.le)]))).exists
  refine ⟨k + A * k, fun 𝔭 good p q f => ?_⟩
  have pA : 0 ≤ A := (norm_nonneg _).trans (top 0)
  have inside {t} (z : R.ψ t ≠ 0) : R.β t = 1 := R.one (by linarith [R.narrow z, R.small])
  obtain ⟨a, ⟨pa, la⟩, ratio⟩ : ∃ a ∈ Set.Icc 0 A, ∀ t, graph (c p) t ≠ 0 → R.ψ (t + s) = a * R.β (t + s) := by
    by_cases! e : ∀ t, graph (c p) t ≠ 0 → R.ψ (t + s) = 0
    · exact ⟨0, ⟨le_rfl, pA⟩, by simpa⟩
    obtain ⟨t, g, z⟩ := e
    refine ⟨_, ⟨R.nonneg.1 _, le_of_abs_le (top (t + s))⟩, fun t' g' => ?_⟩
    obtain o | o := eq_or_ne (R.β (t' + s)) 0
    · rw [o, mul_zero]; exact of_not_not fun z => by simp [inside z] at o
    obtain rfl := Tests.Global.graph_apart (h.fixed p) g g' (abs_lt.2 (by constructor <;> linarith [abs_le.1 (R.wide o), abs_le.1 (R.narrow z), R.small, log_two_gt_d9]))
    rw [inside z, mul_one]
  have v : R.V s p = a * R.W s p := by
    rw [(R.eq s good q f).1, (R.eq s good q f).2, band, band, ← tsum_mul_left]
    exact tsum_congr fun t => by have := ratio t; grind only
  have zero := order_zero (F := fun t => R.ψ t - a * R.β t) (r := 1 / 5) h (by fun_prop) cont (fun t z => R.wide fun o => by have := @inside t; grind only)
    fun t g => sub_eq_zero.2 (ratio t g)
  have le := h.abs_le (p := p) (θ := fun y => R.β (s - Y.pos y) * θ y) (nice (f := fun y => exp (Y.pos y) / fdeg n) cβ R.wide (by fun_prop)) fun y => by
    obtain z | z := eq_or_ne (R.β (s - Y.pos y)) 0
    · simp [z]
    · rw [abs_mul, abs_of_nonneg (R.nonneg.2 _)]; exact mul_le_mul_of_nonneg_left (small y (R.wide z)) (R.nonneg.2 _)
  replace apart := apart 𝔭 p q
  rw [plain p cβ R.wide, ← (R.eq s good q f).2] at le
  rw [plain p cψ R.narrow, ← (R.eq s good q f).1, map_sub, eq p f, abs_of_nonneg ((R.le s).1 p)] at apart
  rw [show R.profile θ s = (2⁻¹ : ℝ) • ((fun y => (R.ψ (s - Y.pos y) - a * R.β (s - Y.pos y)) * θ y) + a • (fun y => R.β (s - Y.pos y) * θ y) +
    fun y => R.ψ (s - Y.pos y) * (exp (Y.pos y) / fdeg n)) by ext; dsimp [profile]; ring, map_smul, map_add, map_add, zero, map_smul, plain p cψ R.narrow, ← (R.eq s good q f).1]
  generalize τ p (fun y => R.β (s - Y.pos y) * θ y) = x at le apart
  have w : 0 ≤ R.W s := (R.le s).1.trans (R.le s).2
  have e : blend (R.V s) (R.W s) u p = a / 2 * clip (R.W s) u p := by
    obtain z | z := eq_or_ne (R.W s p) 0
    · simp [blend, clip, z]
    · dsimp [blend]; rw [v]; field_simp
  have near : |clip (R.W s) u p - x - R.W s p| ≤ |u p - x| ∧ |clip (R.W s) u p - x - R.W s p| ≤ 2 * R.W s p := by
    dsimp [clip]; generalize R.W s p = w, u p = u at le ⊢; clear * - le; grind
  have := mul_nonneg pk (special_nonneg c 𝔭 p)
  rw [show _ - _ = a / 2 * (clip (R.W s) u p - x - R.W s p) by rw [e, v, smul_eq_mul, smul_eq_mul]; ring, abs_mul, abs_of_nonneg (by positivity)]
  obtain l | l := le_or_gt (R.V s p) (k * Cover.special c 𝔭 p)
  · grw [near.2]; nlinarith
  · grw [near.1, apart l]; nlinarith

end NestedBandPair
end FormsAsCovers.Summit.Fibres
