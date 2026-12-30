import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.DegreeChoice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.RestrictedRankBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open Summit.Transport (IsAmple)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex}

theorem areTied_scalar {n} (ψ : X.E n) {a b : Deg H} (e : (X.val n · ψ) = (b - a).1) : Join.AreTied X a b := by
  let x (ψ) : Subring.center X.self.Ring := ⟨fun _ => .diag _ ((X.chart n).x ψ), Subring.mem_center_iff.2 fun s => funext fun k =>
    (Laurent.UltraPower.mk_surjective late (s k)).elim fun z e => by
      rw [Pi.mul_apply, Pi.mul_apply, ← e]
      exact (Commute.map (funext fun i => (Laurent.Apart.commute (y := z i) (.of_fixed ((X.chart n).smul_x · ψ))).eq.symm : Commute z fun _ => (X.chart n).x ψ) (Laurent.UltraPower.mk late)).eq⟩
  have mem (ψ) : (x ψ).1 ∈ X.self.all.sec (X.val n · ψ) :=
    Summit.Model.Over.mem_of_chart (Y := X.self) (n := n) (Q := fun G => G ψ) (by fun_prop) ((X.self.variety n).unit_mem fun _ => le_rfl)
  exact ⟨x ψ, x (-ψ), e ▸ mem ψ, X.self.sec_le (fun v => by simp [congrFun e v]) (mem (-ψ)), Subtype.ext (funext fun _ => by
    simp only [x, Subring.coe_mul, Pi.mul_apply, ← map_mul, ← AddChar.map_add_eq_mul]; simp)⟩

theorem areTied_unit {a b : Deg H} (κ : ℚ) {i} (e : (b - a).1 = (κ : ℝ) • D.unit i) : Join.AreTied X a b :=
  let ⟨_, φ, _, val⟩ := D.scalar D.labels.one_mem (c.mem i)
  areTied_scalar (κ • φ) (e ▸ funext fun _ => by simp [map_rat_smul, val, Data.unit, c.terms i, Rat.smul_def])

variable [NeZero d] (p : PolarisationChoice D H)

namespace PolarisationChoice

abbrev A : Deg H := ⟨_, p.wide.own⟩

abbrev plain (N : ℝ) : Deg H := (1 - p.κ : ℝ) • (p.Q + p.h) + (1 - p.r : ℝ) • p.R + (N - 1) • p.Z

theorem signs (v) : 0 ≤ p.A.1 v ∧ 0 ≤ p.R.1 v ∧ 0 ≤ p.Z.1 v ∧ 0 ≤ p.Q.1 v ∧ 0 ≤ p.h.1 v ∧ p.h.1 v ≤ p.A.1 v + p.R.1 v + p.Z.1 v :=
  have a : 0 ≤ p.A.1 v := (majorant_pos _).le
  ⟨a, p.R0 v, Data.nonneg p.base v, D.hosts.holds.nonneg _ v, p.le.1 v, by
    nlinarith only [a, show 0 ≤ p.R.1 v from p.R0 v, p.slack.2, show p.h.1 v ≤ p.r * p.A.1 v + (p.r / 2 * p.R.1 v + p.Z.1 v) from p.le.2 v]⟩

structure StepScaleParameters where
  (x y e : ℝ) (θ : ℚ)
  pos : 0 < x ∧ 0 < e ∧ (0 : ℝ) < θ
  le : x ≤ y ∧ y ≤ 1
  small : 4 * e ≤ θ * p.r ∧ (θ : ℝ) ≤ 1 / 4 ∧ (p.κ : ℝ) ≤ 1 / 2
  under : Cvx (p.h - (4 * e) • p.A)
  alone : D.other ≠ 0 ∨ p.R = 0 ∧ y = x

namespace StepScaleParameters
variable {p} (s : p.StepScaleParameters) (S : Scales) {N : ℝ}

abbrev degree (N : ℝ) : Deg H := s.e • (p.A + s.x • p.h + s.y • p.R + (s.x * N) • p.Z)

abbrev back (t : ℝ) : ℝ × ℝ := (t - 4 * s.θ * s.y, t - 4 * s.θ * s.x)

theorem tiny : 8 * s.e ≤ s.θ := by nlinarith only [s.small.1, s.pos.2.2, p.slack.2]

theorem ample (two : 2 ≤ N) : IsAmple (X.self.all.rich H) (s.degree N) := by
  obtain ⟨_, e0, -⟩ := s.pos
  exact ample_of p.ample (mul_pos e0 s.pos.1) ((((Cvx.of (a := p.A) (D.half.pull Divisors.majorant_mem)).add (p.cR.smul (s.pos.1.le.trans s.le.1))).add
    (p.cZ.smul (x := s.x * N) (by positivity))).smul e0.le).congr _

theorem under_half (two : 2 ≤ N) : Cvx ((2⁻¹ : ℝ) • (p.Q + p.h + p.R + N • p.Z) - s.degree N) ∧ Cvx (p.plain N - (2⁻¹ : ℝ) • (p.Q + p.h + p.R + N • p.Z)) := by
  have l {x} (k : x ≤ 1) : 0 ≤ 1 / 4 - s.e * x := by nlinarith only [s.tiny, s.small.2.1, s.pos.2.1, k]
  have x := l (s.le.1.trans s.le.2)
  exact ⟨(((((p.cQ.smul (x := 2⁻¹) (by simp)).add (s.under.smul (x := 4⁻¹) (by simp))).add ((cvx p.ample).smul x)).add (p.cR.smul (x := 2⁻¹ - s.e * s.y) (by linarith only [l s.le.2]))).add
    ((p.cZ.smul (zero_le_two.trans two)).smul (x := 2⁻¹ - s.e * s.x) (by linarith only [x]))).congr,
    ((((p.cQ.add (cvx p.ample)).smul (sub_nonneg.2 s.small.2.2)).add (p.cR.smul (sub_nonneg.2 p.slack.2))).add (p.cZ.smul (x := N / 2 - 1) (by linarith only [two]))).congr⟩

theorem degree_le {φ : ℝ} (m : φ ∈ Icc 0 (2 * (s.θ * s.x))) (q : Level) : (s.degree (S.N q) + ((s.θ + φ) * p.κ) • p.ϑ q.1.1).1 ≤
    ((s.θ : ℝ) • (p.net S).ω q.1 + φ • (p.net S).h q.1 + (p.plane S).row (4 * s.θ * s.y, s.θ * s.x / 2) q).1 := fun v => by
  obtain ⟨⟨A, R, Z, Q, h, le⟩, x0, e0, θ0⟩ := And.intro (p.signs v) s.pos
  have y0 := x0.trans_le s.le.1
  have up : (1 - p.κ) * (p.Q.1 v + p.r * p.A.1 v) + p.κ * (p.ϑ q.1.1).1 v ≤ ((p.net S).ω q.1).1 v := le_max_of_le_right (congrFun (p.polar_eq ((p.r : ℝ) • majorant) q.1.1) (D.pr v)).ge
  have κ : (0 : ℝ) ≤ 1 - p.κ := by linarith only [s.small.2.2]
  have xy := mul_le_mul_of_nonneg_left s.le.1 θ0.le
  have ex := mul_le_mul_of_nonneg_right s.tiny x0.le
  have ey := mul_le_mul_of_nonneg_right s.tiny y0.le
  have p₁ := mul_pos θ0 x0
  have a : s.e + s.e * s.x ≤ s.θ * p.r * (1 - p.κ) := by nlinarith only [s.small, mul_le_of_le_one_right e0.le (s.le.1.trans s.le.2), e0]
  have r : φ * p.r + s.e * s.x + s.e * s.y ≤ 4 * s.θ * s.y := by linarith only [mul_le_mul_of_nonneg_left p.slack.2 m.1, m.2, xy, ex, ey, p₁]
  have z : φ + s.e * s.x + s.e * s.x * S.N q ≤ 4 * s.θ * s.y + s.θ * s.x / 2 * (S.N q - 1) := by nlinarith only [m.2, xy, ex, p₁, S.two q]
  change s.e * (p.A.1 v + s.x * p.h.1 v + s.y * p.R.1 v + s.x * S.N q * p.Z.1 v) + (s.θ + φ) * p.κ * (p.ϑ q.1.1).1 v ≤ s.θ * ((p.net S).ω q.1).1 v +
    φ * ((1 - p.κ) * (p.Q.1 v + p.h.1 v) + p.κ * (p.ϑ q.1.1).1 v - (p.r * p.R.1 v + p.Z.1 v)) + (4 * s.θ * s.y * (p.R.1 v + p.Z.1 v) + s.θ * s.x / 2 * (S.N q - 1) * p.Z.1 v)
  linarith only [mul_le_mul_of_nonneg_left up θ0.le, mul_le_mul_of_nonneg_right a A, mul_le_mul_of_nonneg_right r R, mul_le_mul_of_nonneg_right z Z,
    mul_le_mul_of_nonneg_left le (mul_pos e0 x0).le, mul_nonneg (mul_nonneg θ0.le κ) Q, mul_nonneg (mul_nonneg m.1 κ) (add_nonneg Q h)]

include s in
theorem no_sections {U} (cv : IsConvex U) (α : ℝ) {β : ℝ} (neg : β < 0) (i) : ∀ᶠ m in Variety.late, X.self.secs (D.π U + ↑((p.plane S).row (α, β) (i, m))) = ⊥ := by
  classical
  have key {α β : ℝ} (neg : β < 0) (ok : D.other ≠ 0 ∨ α = β) : ∀ᶠ m in Variety.late, X.self.secs (D.π U + ↑((p.plane S).row (α, β) (i, m))) = ⊥ :=
    ((p.plane S).empty (𝓑 := {0, (α, β)}) (ok.imp_right fun e => by simp [e]) (a := ⟨0, by simp⟩) (b := ⟨(α, β), by simp⟩) (fun l => neg.not_ge l.2) cv i).mono fun m e =>
      (congrArg (fun g : Deg H => X.self.secs (D.π U + g.1)) (show (p.plane S).row (α, β) (i, m) = (p.plane S).row (α, β) (i, m) - (p.plane S).row 0 (i, m) by
        simp only [Plane.row, Prod.fst_zero, Prod.snd_zero]; module)).trans e
  obtain ok | ⟨e, -⟩ := s.alone
  · exact key neg (.inl ok)
  filter_upwards [key (β := β / 2) (by linarith only [neg]) (.inr rfl), ((S.top i).const_mul_atTop (neg_pos.2 neg)).eventually_ge_atTop (2 * (α - β))] with m no l
  refine bot_unique ((Summit.Model.Over.IsCleared.sections_le_of_le (add_le_add le_rfl fun v => ?_)).trans no.le)
  change α * (p.R.1 v + p.Z.1 v) + β * (S.N (i, m) - 1) * p.Z.1 v ≤ β / 2 * (p.R.1 v + p.Z.1 v) + β / 2 * (S.N (i, m) - 1) * p.Z.1 v
  rw [show p.R.1 v = 0 from congr($(e).1 v)]
  linarith only [mul_le_mul_of_nonneg_right l (p.signs v).2.2.1]

theorem exists_source (t : ℝ) : ∃ κ : ℚ, ∀ᶠ q : Level in levels, letI R := p.net S
    ((t - 3 * s.θ) • R.ω q.1 + (p.plane S).row (s.back t) q).1 ≤ ((R.exists_regraded_reading q).choose (t • (R.h q.1 + R.ray q) - (s.degree (S.N q) + (κ : ℝ) • p.ϑ q.1.1))).1 := by
  have pos := mul_pos s.pos.2.2 s.pos.1
  obtain ⟨φ, lo, hi⟩ := exists_rat_btwn (lt_two_mul_self pos)
  refine ⟨(s.θ + φ) * p.κ, eventually_levels.2 (.of_forall fun i => ?_)⟩
  obtain ⟨U, cv, own⟩ := (p.net S).own i
  filter_upwards [s.no_sections S (Divisors.smul_mem s.pos.2.2.le cv) (4 * s.θ * s.y - φ) (β := s.θ * s.x / 2 - φ) (by linarith only [lo, pos]) i] with m no
  have le := sub_nonneg.2 (s.degree_le S ⟨(pos.trans lo).le, hi.le⟩ (i, m))
  rw [map_smul, ← own] at no
  refine le_trans (sub_nonneg.1 ((add_nonneg (add_nonneg le (smul_nonneg (a := (2 * s.θ - φ : ℝ)) ?_ ((p.net S).le i).1))
    (smul_nonneg (a := 7 / 2 * (s.θ * s.x) * (S.N (i, m) - 1)) (by nlinarith only [pos, S.two (i, m)]) (Data.nonneg p.base))).trans_eq ?_))
    ((((p.net S).exists_regraded_reading (i, m)).choose_spec.1 _).2 (t - φ) (bot_unique ((Summit.Model.Over.IsCleared.sections_le_of_le (sub_nonneg.1 (le.trans_eq ?_))).trans no.le)))
  · linarith only [hi, mul_le_of_le_one_right s.pos.2.2.le (s.le.1.trans s.le.2)]
  all_goals simp only [Plane.row]; push_cast; module

end StepScaleParameters
end PolarisationChoice

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
