import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.IsolatingDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds

namespace FormsAsCovers.Infinity.True.Single

open Grand NumberField Filter Topology Set
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsGauss base)
open FormsAsCovers.Tube (view)
open Near.Copy (IsWhole isWhole)
open Polar (HasLabel large)
open scoped ContDiff

variable {P Q : Type} {Y : Tests.Space P}

theorem isFactor_iff {F : Norm.Fibre Y} {g} : IsFactor Y F.z F.H g ↔ g ∈ F.coords := by
  refine ⟨fun ⟨R, one, a, b, c⟩ => ?_, fun ⟨⟨A, _, a⟩, ⟨B, _, b⟩, C, _, c⟩ =>
    ⟨1 + A + B + C, by linarith, fun p => by linarith [a p], b.mono (by linarith), c.mono (by linarith)⟩⟩
  have p := zero_le_one.trans one
  exact ⟨⟨R, p, a⟩, ⟨R, p, b⟩, R, p, c⟩

theorem exists_ring {a b : ℝ} (pos : 0 < a) (le : a ≤ b) : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∈ Icc a b, β (t ^ 2) = 1) ∧ ∀ t ≥ 0, β (t ^ 2) ≠ 0 → t ∈ Icc (a / 2) (2 * b) := by
  let β : ContDiffBump (b ^ 2) := ⟨b ^ 2 - a ^ 2 / 2, b ^ 2 - a ^ 2 / 4, by nlinarith, by nlinarith⟩
  refine ⟨β, β.contDiff, fun t ⟨_, _⟩ => β.one_of_mem_closedBall (show |t ^ 2 - b ^ 2| ≤ b ^ 2 - a ^ 2 / 2 from abs_le.2 ⟨by nlinarith, by nlinarith⟩), fun t _ ne => ?_⟩
  obtain ⟨_, _⟩ := abs_lt.1 (show |t ^ 2 - b ^ 2| < b ^ 2 - a ^ 2 / 4 from not_le.1 (mt β.zero_of_le_dist ne))
  constructor <;> nlinarith

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Divisors P] [Divisors Q] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → Chain (base n)}
  [NeZero n] [IsGauss (Fld n)] (h : LiesOver pr S φ c) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Patch.Complexify n k}
  {K' : Patch.Complexify (base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (base n) i) {y : ℝ} {δ₀ : ℂ} (inPhasePairs : ∀ p, pr p ∈ Phase.inPhasePairs K K' y δ₀)
include h hi two rot inPhasePairs

theorem eventually_fourth (py : 0 < y) (hY : IsWhole Y) : ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ Z in large Q, ∀ r > 0, ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ →
    ∃ f, IsFactor Y (fun p => (pr p).chain.z) (pull S φ Z) f ∧
      ∀ p κ x, HasLabel K (view (pr p).chain 1) κ x → ‖detAt x‖ ∈ Icc 2⁻¹ 3 → ‖yAt x‖ ∈ Icc r y₀ → f p = ψ (detAt x ^ 4) := by
  have complex q (g : GL (Fin (base n)) 𝔸) (comm : Commute g.1 (K'.rot.map Int.cast)) : Patch.IsComplex K' (g • view (c q) 1) := by
    simpa [view, Tube.reframe, mul_smul] using Boundary.Leaf.isComplex_view (n := base n) hi rot (h.chains.1 q)
      ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩
      (inv_mem (Boundary.Leaf.reframe_mem (n := base n) hi two (rot ▸ comm)))
  let B := Polar.labels K' (c := fun q => view (c q) 1) (.moved ⟨h.chains.2, h.chains.3⟩ _) complex
  obtain ⟨y₁, p₁, lifts⟩ := B.eventually_lifts
  filter_upwards [Ioc_mem_nhdsGT py, Ioc_mem_nhdsGT (show 0 < y₁ / 24 by positivity)] with y₀ ⟨pos, small⟩ smaller
  filter_upwards [lifts, Polar.eventually_above B.convex_z] with Z lifts above r pr' ψ smooth
  let F := B.fibre isWhole above
  obtain ⟨α, sα, α₁, α₀⟩ := exists_ring (a := 2⁻¹) (b := 3) (by simp) (by norm_num)
  obtain ⟨β, sβ, β₁, β₀⟩ := exists_ring (a := 2⁻¹ * min r y₀) (b := 3 * y₀) (by positivity) (by linarith [min_le_right r y₀])
  have ring (a b : ℝ) : IsCompact (norm ⁻¹' Icc a b : Set ℂ) :=
    (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2
  let Good p x := (∃ κ, HasLabel K (view (pr p).chain 1) κ x) ∧ ‖detAt x‖ ∈ Icc 2⁻¹ 3 ∧ ‖yAt x‖ ∈ Icc r y₀
  have ne {p x} (good : Good p x) : detAt x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by simp) good.2.1.1)
  have cell κ {ψ : ℂ → ℝ} (smooth : ContDiff ℝ ∞ ψ) : ∃ f ∈ F.coords, ∀ p x, Good p x → f (φ p) = {q | ∃ v, B.Lies 3 κ q v}.indicator (fun _ => ψ (detAt x ^ 4)) (φ p) := by
    let θ : Norm.Fn 1 := ⟨fun x => ψ (δ₀ * x.1 0 0 ^ 4) * (α (‖x.1 0 0‖ ^ 2) * β (‖x.2.1 0 * x.2.2 0‖ ^ 2)),
      (smooth.comp (by fun_prop)).mul ((sα.comp (.norm_sq ℝ (by fun_prop))).mul (sβ.comp (.norm_sq ℝ (by fun_prop)))), fun c d e x => by
        simp only [rescale, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm c _ d, norm_mul (c * d), e, one_mul]⟩
    obtain ⟨f, mem, on, off⟩ := Polar.Labels.exists_coord (L := B) (F := F) (κ := κ) isWhole le_rfl θ (fun γ _ x => by simp [Subsingleton.elim γ 1, Norm.translate])
      (((ring (2⁻¹ / 2) (2 * 3)).prod (ring (2⁻¹ * min r y₀ / 2) (2 * (3 * y₀)))).image (f := fun v => (fun _ _ => v.1, 1, fun _ => v.2)) (by fun_prop))
      (forall_mem_image.2 fun v ⟨⟨a, _⟩, b, d⟩ => ⟨one_ne_zero, Function.ne_iff.2 ⟨0, norm_pos_iff.1 (lt_of_lt_of_le (by positivity) b)⟩, lifts F isWhole rfl rfl _ one_ne_zero
        (by simpa [detAt] using lt_of_lt_of_le (a := 0) (by simp) a) (by simp [yAt, detAt, dotProduct]; grw [d, ← a]; norm_num; linarith [smaller.2])⟩) fun x ne => by
        obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ne)
        replace b := β₀ _ (norm_nonneg _) b
        have p := left_ne_zero_of_mul (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) b.1))
        exact ⟨_, ⟨(_, _), ⟨α₀ _ (norm_nonneg _) a, b⟩, rfl⟩, 1, one_mem _, (x.2.1 0)⁻¹, x.2.1 0, by simp [p], by simp [rescale, Norm.translate, funext_iff, p]⟩
    refine ⟨f, mem, fun p x good => ?_⟩
    by_cases lies : φ p ∈ {q | ∃ v, B.Lies 3 κ q v}
    swap; · rw [indicator_of_notMem lies]; exact not_imp_comm.1 (off _) lies
    rw [indicator_of_mem lies]
    obtain ⟨_, q, ⟨ν, has, key⟩, -⟩ := lies
    obtain ⟨⟨_, lab⟩, det, low, up⟩ := id good
    have label : HasLabel K' (view (pr p).det 1) ν.1 q := by rw [h.det p (h.mem (Base.legs_pos lab).1)]; exact has
    obtain ⟨g, u, -⟩ := Base.moduli (inPhasePairs p).1 lab (ne good) (up.trans small) label
    rw [on _ q ⟨q, ⟨ν, has, key⟩, 1, 1, by simp, by simp [rescale]⟩]
    obtain ⟨b', hb', -, r'⟩ := label
    obtain ⟨b, hb, -, rep⟩ := lab
    dsimp only [θ]
    rw [← Phase.phase_eq (inPhasePairs p) hb rep (ne good) (up.trans small) hb' r', g, u, norm_mul, α₁ _ det,
      β₁ _ ⟨by grw [← det.1, ← low, min_le_left], by grw [det.2, up]⟩, mul_one, mul_one]
  have glue (s : Finset B.Cell) : ∃ f ∈ F.coords, ∀ p x, Good p x → ∀ κ ∈ s, (∃ v, B.Lies 3 κ (φ p) v) → f (φ p) = ψ (detAt x ^ 4) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | cons ν s _ ih =>
      obtain ⟨⟨f, mf, ef⟩, ⟨g, mg, eg⟩, u, mu, eu⟩ := And.intro ih (And.intro (cell ν smooth) (cell ν (contDiff_const (c := 1))))
      refine ⟨g + (1 - u) * f, add_mem mg (mul_mem (sub_mem (one_mem _) mu) mf), fun p x good κ m lies => ?_⟩
      dsimp; rw [eg p x good, eu p x good]
      by_cases on : φ p ∈ {q | ∃ v, B.Lies 3 ν q v}
      · simp only [indicator_of_mem on]; ring
      simp only [indicator_of_notMem on, ef p x good κ ((Finset.mem_cons.1 m).resolve_left fun e => on (e ▸ lies)) lies]; ring
  obtain ⟨s, all⟩ := B.exists_classes (M := 3) (by simp)
  obtain ⟨f, mem, eq⟩ := glue s
  obtain ⟨R, one, le, first, second⟩ := isFactor_iff.2 mem
  have dom (j : ℕ) (ne : j ≠ 0) (d : (Near.Copy.whole Q).Dominates (R • F.H) (F.z * f ^ j)) : Y.Dominates (R • pull S φ Z) ((fun p => (pr p).chain.z) * pull S φ f ^ j) := by
    convert h.pulls.dominates hY (Z := Z) (c := R) (u := F.z * f ^ j) ⟨d.1, d.2⟩ using 1
    rw [← h.pull_z, show F.z = (c · |>.z) from funext fun _ => Chain.smul_z ..]; ext p; by_cases m : p ∈ S <;> simp [pull, m]
  refine ⟨pull S φ f, ⟨R, one, fun p => (norm_indicator_le_norm_self (E := ℝ) ..).trans (le _), by simpa using dom 1 (by simp) (by simpa), dom 2 (by simp) second⟩,
    fun p κ x lab det size => ?_⟩
  have good : Good p x := ⟨⟨κ, lab⟩, det, size⟩
  have z := Base.legs_pos lab; have legs := Pole.legs_det (pr p)
  obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ (pr p).det_fixed (z.1.trans_eq legs.1.symm) (z.2.trans_eq legs.2.symm)
  have has : HasLabel K' _ _ q := ⟨b', hb', rfl, r'⟩
  have modulus := (Base.moduli (inPhasePairs p).1 lab (ne good) (size.2.trans small) has).1
  rw [h.det p (h.mem z.1)] at has
  let ν : B.Cell := ⟨has.isUnit.unit, has.commute (by simpa using complex (φ p) 1 (.one_left _)) (by simpa [detAt] using modulus.trans_ne (norm_ne_zero_iff.2 (ne good)))⟩
  obtain ⟨μ, m, key⟩ := all ν
  exact (indicator_of_mem (h.mem z.1) _).trans (eq p x good μ m ⟨_, q, ⟨ν, has, key⟩, 1, 1, by simp, rfl⟩)

end FormsAsCovers.Infinity.True.Single
