import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.PlateauHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.ThickDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.LargeFunctionAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {p : PolarisationChoice D H} (s : p.StepScaleParameters) {N K : ℝ}

namespace PolarisationChoice.StepScaleParameters

abbrev step (N : ℝ) : Deg H := (4 * s.θ * s.y) • (p.R + p.Z) + (4 * s.θ * s.x * (N - 1)) • p.Z

theorem step_mem (two : 2 ≤ N) : Cvx (s.step N) ∧ Cvx ((4 * s.θ : ℝ) • (p.R + N • p.Z) - s.step N) := by
  obtain ⟨x0, -, θ0⟩ := s.pos
  have cZ := p.cZ.smul (sub_nonneg.2 (one_le_two.trans two))
  exact ⟨((((p.cR.add p.cZ).smul (x0.le.trans s.le.1)).add (cZ.smul x0.le)).smul (x := 4 * s.θ) (by positivity)).congr,
    ((((p.cR.add p.cZ).smul (sub_nonneg.2 s.le.2)).add (cZ.smul (sub_nonneg.2 (s.le.1.trans s.le.2)))).smul (x := 4 * s.θ) (by positivity)).congr⟩

theorem polar_le {C} {v : P → ℝ} (two : 2 ≤ N) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (own : p.Q.1 ≤ (C : ℝ) • p.A.1) (le : s.x • p.A.1 + (s.y • p.R.1 + (s.x * N) • p.Z.1) ≤ v) :
    0 ≤ v ∧ s.x • (p.Q + p.h + (2 * K) • (p.R + N • p.Z)).1 ≤ (C + 2 * K + 1) • v := by
  have x0 := s.pos.1; have y0 := x0.trans_le s.le.1
  refine forall_and.1 fun i => ?_
  obtain ⟨A, R, Z, -, -, h⟩ := p.signs i
  replace le : s.x * p.A.1 i + (s.y * p.R.1 i + s.x * N * p.Z.1 i) ≤ v i := le i
  refine ⟨le_trans (a := (0 : ℝ)) (by positivity) le, ?_⟩
  change s.x * (p.Q.1 i + p.h.1 i + 2 * K * (p.R.1 i + N * p.Z.1 i)) ≤ (C + 2 * K + 1) * v i
  grw [← le, ← s.le.1, h, show p.Q.1 i ≤ C * p.A.1 i from own i]
  linarith only [show 0 ≤ C * s.x * (p.R.1 i + N * p.Z.1 i) + 2 * K * s.x * p.A.1 i by positivity, mul_le_mul_of_nonneg_left (one_le_two.trans two) (mul_nonneg x0.le Z)]

theorem step_le {u g : Deg H} {M z Θ : ℝ} {v : P → ℝ} (two : 2 ≤ N) (deep : 1 ≤ s.x * N) (cu : Cvx u) (under : Cvx (g - u) ∧ u.1 ≤ g.1) (ray : Cvx (g - (4 : ℝ) • (p.R + N • p.Z)))
    (m : z ∈ Icc 0 (2 * (s.θ * s.x))) (le : s.x • p.A.1 + (s.y • p.R.1 + (s.x * N) • p.Z.1) ≤ v) (polar : 0 ≤ v ∧ s.x • g.1 ≤ M • v) (M0 : 0 ≤ M) (large : 3 * s.θ ≤ Θ) :
    Cvx (s.step N + z • u) ∧ Cvx (Θ • g - (s.step N + z • u)) ∧ (s.step N + z • u).1 ≤ (s.θ * (8 + 2 * M)) • v := by
  obtain ⟨⟨x0, -, θ0⟩, a, b⟩ := And.intro s.pos (s.step_mem two)
  refine ⟨a.add (cu.smul m.1), (((b.add (ray.smul θ0.le)).add (under.1.smul m.1)).add ((under.1.add cu).smul (x := Θ - s.θ - z)
    (by linarith only [large, m.2, mul_le_of_le_one_right θ0.le (s.le.1.trans s.le.2)]))).congr, fun i => ?_⟩
  obtain ⟨A, R, Z, -⟩ := p.signs i
  have v0 : 0 ≤ v i := polar.1 i
  have first : s.y * (p.R.1 i + p.Z.1 i) + s.x * (N - 1) * p.Z.1 i ≤ 2 * v i := by
    linarith only [show s.x * p.A.1 i + (s.y * p.R.1 i + s.x * N * p.Z.1 i) ≤ v i from le i, mul_le_mul_of_nonneg_right (s.le.2.trans deep) Z, mul_nonneg x0.le A,
      mul_nonneg x0.le Z, mul_nonneg (x0.le.trans s.le.1) R]
  have second : z * u.1 i ≤ 2 * s.θ * (M * v i) := by
    have := m.1
    grw [under.2 i, (le_div_iff₀' x0).2 (show s.x * g.1 i ≤ M * v i from polar.2 i), m.2]; exact le_of_eq (by field_simp)
  change 4 * s.θ * s.y * (p.R.1 i + p.Z.1 i) + 4 * s.θ * s.x * (N - 1) * p.Z.1 i + z * u.1 i ≤ s.θ * (8 + 2 * M) * v i
  linarith only [mul_le_mul_of_nonneg_left first θ0.le, second]

def Bears {Y : X.Over} (N K : ℝ) (g : Degrees X H) (M : Y.Mod H) (r C : ℝ) : Prop := ∀ ⦃a⦄, In K g.p a → Summit.Model.dim M a ≤ C ∧ ∀ z ∈ Icc 0 (2 * (s.θ * s.x)),
  letI v := s.step N + z • g.u; Summit.Model.Over.Kernels M a v r ∧ (In K g.p (a + v) → Summit.Model.dim M (a + v) ≤ Summit.Model.dim M a + r)

end PolarisationChoice.StepScaleParameters

set_option maxHeartbeats 800000 in
theorem IsRun.isStout [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {N far b T k 𝓣 ε j} {E : Middle.Scene c.toSetup X N far} {a q} {S : E.I × ℕ → ℝ} {A : Covers.Setting E H b T k 𝓣 ε}
    (h : IsRun p A S) {o : E.window} {τ : ℝ} {r C : NNReal} (two : 2 ≤ S q) (mem : 2 * b.T ≤ τ ∧ τ ≤ b.K) (eq : A.fixed τ a q = A.fixed τ o q - s.step (S q))
    (bears : s.Bears (S q) (b.K + 3) (A.g q) (A.M q j) r C) : A.IsStout a o j τ (b.T ⊓ s.θ * s.x) r C q := by
  have z0 := lt_min b.mem.1 (mul_pos s.pos.2.2 s.pos.1)
  have z₁ := min_le_left b.T (s.θ * s.x); have z₂ := min_le_right b.T (s.θ * s.x)
  generalize b.T ⊓ s.θ * s.x = z at z0 z₁ z₂
  obtain ⟨cv, short⟩ := s.step_mem two
  have row : A.fixed τ o q = (A.r q).row τ (A.level o) := by rw [Setting.fixed, (A.aside o).resolve_right (·.1 o.2), Pi.zero_apply, add_zero]
  have K0 := one_pos.trans_le A.one
  have win {v} (cv : Cvx v) (l : Cvx ((2 * b.K)⁻¹ • (A.r q).Z + z • (A.g q).u - v)) : InConvexDegreeRange (b.T / 4) (A.g q).u (b.K + 2) (A.g q).p (A.fixed τ o q - v) :=
    ⟨(l.add ((A.r q).pos (τ - z - b.T / 4) (A.level o - (2 * b.K)⁻¹ - z - b.T / 4) (1 - z - b.T / 4) rfl (by linarith only [mem.1, z₁, z0])
      (by linarith only [(h.levels o).1, h.y, z₁, z0]) (by linarith only [A.half, z₁])).1).congr (by rw [row, (A.r q).eq]; module),
    ((cv.add ((A.g q).le.smul (x := b.K + 2) (by positivity))).add ((A.r q).pos (b.K + 2 - τ) (b.K + 2 - A.level o) (b.K + 1) rfl (by linarith only [mem.2])
      (by linarith only [(A.mem o).2]) (by positivity)).1).congr (by rw [row, (A.r q).eq]; module)⟩
  have inside {a} (w : InConvexDegreeRange (b.T / 4) (A.g q).u (b.K + 2) (A.g q).p a) : In (b.K + 3) (A.g q).p (a + (A.g q).h) :=
    ⟨(((w.low.add ((A.g q).cu.smul b.quarter.le)).add (A.g q).near.1).add ((A.g q).cp.smul (x := b.K + 2) (by positivity))).congr, (w.high.add (A.g q).near.2).congr⟩
  have first := win (cv.add ((A.g q).cu.smul z0.le)) ((short.add ((p.cR.add (p.cZ.smul (zero_le_two.trans two))).smul (x := 1 - 4 * s.θ) (by linarith only [s.small.2.1]))).congr
    (by rw [h.Z, inv_smul_smul₀ (by positivity)]; module))
  rw [← sub_sub, ← eq] at first
  have second := inside (win .zero (((A.r q).cZ.smul (x := (2 * b.K)⁻¹) (by positivity)).add ((A.g q).cu.smul z0.le)).congr)
  obtain ⟨size, bears⟩ := bears (inside first)
  have step : A.fixed τ o q - A.fixed τ a q = s.step (S q) := by rw [eq, sub_sub_cancel]
  have jump := (bears z ⟨z0.le, by linarith only [z0, z₂]⟩).2
  rw [show A.fixed τ a q - z • (A.g q).u + (A.g q).h + (s.step (S q) + z • (A.g q).u) = A.fixed τ o q + (A.g q).h by rw [← step]; abel] at jump
  exact ⟨z0, step ▸ cv, first, step ▸ (bears (2 * z) ⟨by positivity, by linarith only [z₂]⟩).1, jump (by rwa [sub_zero] at second), size⟩

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
