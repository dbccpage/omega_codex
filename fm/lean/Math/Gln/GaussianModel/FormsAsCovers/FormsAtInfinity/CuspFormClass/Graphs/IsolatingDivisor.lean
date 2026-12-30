import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.FiniteDepthBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.DeterminantPhase

namespace FormsAsCovers.Infinity.True.Single

open Grand NumberField Filter Topology
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor IsGauss base)
open FormsAsCovers.Tube (view)
open Polar (HasLabel)

noncomputable def sect (v : ℂ × ℝ) : ℂ := v.1 ^ 4 / ((‖v.1‖ ^ 2 * (1 + v.2 ^ 2)) ^ 5 : ℝ)

theorem continuousAt_sect {v : ℂ × ℝ} (ne : v.1 ≠ 0) : ContinuousAt sect v :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (Complex.ofReal_ne_zero.2 (by positivity))

theorem eventually_root {b : ℂ} (ne : b ≠ 0) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ ε in 𝓝 0, ∀ v ∈ (norm ⁻¹' Set.Icc 2⁻¹ 2) ×ˢ Set.Icc 0 1, v.2 + ‖sect v - sect (b, 0)‖ ≤ ε → ∃ c, c ^ 4 = b ^ 4 ∧ ‖v.1 - c‖ ≤ δ := by
  refine (((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2).prod
    isCompact_Icc).eventually_forall_of_forall_eventually fun ⟨w, y⟩ m => ?_
  have pos : 0 < ‖w‖ := lt_of_lt_of_le (by simp) m.1.1
  obtain e | lt := (add_nonneg m.2.1 (norm_nonneg (sect (w, y) - sect (b, 0)))).eq_or_lt'
  · obtain ⟨rfl : y = 0, e⟩ := (add_eq_zero_iff_of_nonneg m.2.1 (norm_nonneg _)).1 e
    rw [norm_sub_eq_zero_iff] at e
    have same : ‖w‖ = ‖b‖ := (pow_left_inj₀ pos.le (norm_nonneg b) (n := 6) (by simp)).1 (by have := congrArg norm e; simp [sect] at this; field_simp at this; exact this.symm)
    refine ((Continuous.tendsto' (f := fun z : ℝ × ℂ × ℝ => ‖z.2.1 - w‖) (by fun_prop) _ 0 (by simp)).eventually_le_const p).mono fun _ l _ => ⟨w, ?_, l⟩
    simpa [sect, same, ne] using e
  exact ((continuous_fst.tendsto _).eventually_lt ((continuousAt_snd.add ((continuousAt_sect (v := (w, y)) (norm_pos_iff.1 pos)).sub continuousAt_const).norm).tendsto.comp
    (continuous_snd.tendsto ((0 : ℝ), w, y))) lt).mono fun _ l g => (l.not_ge g).elim

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → Chain (base n)}

variable (pr) in
structure IsTent (K : Patch.Complexify n k) (b : ℂ) (G : P → ℝ) : Prop where
  base : G.FactorsThrough fun p => (pr p).det
  pos (c : ℂ) : c ^ 4 = b ^ 4 → ∃ r > 0, ∀ p κ x, HasLabel K (view (pr p).chain 1) κ x → ‖detAt x - c‖ < r → ‖yAt x‖ < r → 0 < G p

variable [NeZero n] [IsGauss (Fld n)] (h : LiesOver pr S φ c) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Patch.Complexify n k}
  {K' : Patch.Complexify (base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (base n) i) {y : ℝ} {δ₀ : ℂ} (inPhasePairs : ∀ p, pr p ∈ Phase.inPhasePairs K K' y δ₀)
include h hi two rot inPhasePairs

theorem exists_unit (γ : ℂ) {ε : ℝ} (p : 0 < ε) : ∃ u ∈ units Q, (pull S φ u).FactorsThrough (fun p => (pr p).det) ∧
    ∃ a, ∀ {p κ x}, HasLabel K (view (pr p).chain 1) κ x → 2⁻¹ ≤ ‖detAt x‖ → ‖yAt x‖ ≤ y →
    |(γ * sect (detAt x, ‖yAt x‖)).re - (pull S φ u p / (pr p).chain.z + a)| ≤ ε := by
  obtain ⟨f, a, d, bump, zero, near⟩ := Phase.exists_sectorialHarmonic (γ * δ₀) p
  refine ⟨_, Submodule.smul_mem _ a ((show Patch.HasUnits fun q => view (c q) 1 from .moved ⟨h.chains.2, h.chains.3⟩ _).unit (Test.cell (K'.schwartz bump) 0 1)), ?_, d,
    fun {p κ x} has low small => ?_⟩
  · refine (Function.factorsThrough_iff _).2 ⟨fun c => a * (view c 1).G (Test.cell (K'.schwartz bump) 0 1), funext fun p => ?_⟩
    by_cases m : p ∈ S
    exacts [by simp [pull, m, h.det], by simp [pull, m, view, Chain.smul_G, h.zero]]
  have z := Base.legs_pos has; have legs := Pole.legs_det (pr p)
  have ne : detAt x ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ (pr p).det_fixed (z.1.trans_eq legs.1.symm) (z.2.trans_eq legs.2.symm)
  obtain ⟨g, u, -⟩ := Base.moduli (inPhasePairs p).1 has ne small ⟨b', hb', rfl, r'⟩
  obtain ⟨b, hb, -, r⟩ := has
  have e : (view (pr p).det 1).G (Test.cell (K'.schwartz bump) 0 1) = (pr p).chain.z * cellGreen 1 0 f q := by
    simpa [← Pi.zero_def, legs.1] using (r'.green_eq hb' bump zero one_ne_zero 0).2
  refine le_of_eq_of_le ?_ (near q (by simpa [funext_iff] using (r'.tame hb').p_ne) (by rw [g]; nlinarith [sq_nonneg ‖q.2.1 0 * q.2.2 0‖]))
  simp only [pull, Set.indicator_of_mem (h.mem z.1), Function.comp, Pi.smul_apply, smul_eq_mul, ← h.det p (h.mem z.1), e, Phase.sectorialHarmonic, sect]
  rw [g, u, norm_mul, mul_assoc γ, ← Phase.phase_eq (inPhasePairs p) hb r ne small hb' r', ← mul_div_assoc, Complex.div_ofReal_re, mul_div_assoc a, mul_div_cancel_left₀ _ z.1.ne',
    mul_one_add, mul_pow]

theorem exists_isolating_divisor (py : 0 < y) {Y} (F : Norm.Setup Y) (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (ez : F.z = fun p => (pr p).chain.z) {b : ℂ} (big : 2⁻¹ < ‖b‖) {δ : ℝ}
    (pδ : 0 < δ) : ∃ G, IsTent pr K b G ∧ IsConcaveAtInfinity F.toFibre G ∧ (∃ r > 0, ∀ U, IsWellInside F U G ∨ ∃ C, IsConcaveAtInfinity F.toFibre C ∧ IsWellInside F U C ∧
      ∀ {p κ x}, HasLabel K (view (pr p).chain 1) κ x → ‖detAt x - b‖ < r → ‖yAt x‖ < r → C p < 0) ∧ ∃ r > 0,
      ∀ {p κ x}, HasLabel K (view (pr p).chain 1) κ x → ‖detAt x‖ ∈ Set.Icc 2⁻¹ 2 → ‖yAt x‖ ≤ r →
      0 < G p → ∃ c, c ^ 4 = b ^ 4 ∧ ‖detAt x - c‖ ≤ δ := by
  obtain ⟨ε, pε, root⟩ := (eventually_root (b := b) (norm_pos_iff.1 (by linarith)) pδ).exists_gt
  have side (γ : ℂ) : ∃ u, (pull S φ u).FactorsThrough (fun p => (pr p).det) ∧ (IsConcaveAtInfinity F.toFibre (pull S φ u) ∧ IsConcaveAtInfinity F.toFibre ((ε / 18) • F.z - pull S φ u)) ∧
      ∀ {p κ x}, HasLabel K (view (pr p).chain 1) κ x → 2⁻¹ ≤ ‖detAt x‖ → ‖yAt x‖ ≤ y →
      letI t := (γ * (sect (detAt x, ‖yAt x‖) - sect (b, 0))).re
      (0 < pull S φ u p → t ≤ ε / 3) ∧ (t < ε / 18 → ε / 18 * F.z p < pull S φ u p) := by
    obtain ⟨u, unit, same, a, near⟩ := exists_unit h hi two rot inPhasePairs γ (show 0 < ε / 9 by positivity)
    have e (t : ℝ) : pull S φ (fun q => -u q - t * (c q).z) = -pull S φ u - t • F.z := by rw [ez, ← h.pull_z]; ext p; by_cases m : p ∈ S <;> simp [pull, m]
    refine ⟨fun q => -u q - (a - (γ * sect (b, 0)).re - 2 * ε / 9) * (c q).z, fun p q (eq : (pr p).det = _) => by
      rw [e, ez]; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, same eq, ← (Pole.legs_det _).1, eq],
      ⟨e _ ▸ isConcaveAtInfinity_sub_smul (by simpa using (hY _).2 (h.pulls _ (.of_unit unit))) _, ?_⟩, fun {p κ x} has low small => ?_⟩
    · convert isConcaveAtInfinity_sub_smul (F := F) (C := pull S φ u) ((hY _).2 ((h.pulls _ (.of_unit (neg_mem unit))).congr fun p => by by_cases m : p ∈ S <;> simp [pull, m]))
        (-(ε / 18 + (a - (γ * sect (b, 0)).re - 2 * ε / 9))) using 1
      rw [e]; module
    have := abs_le.1 (near has low small)
    simp only [e, ez, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_pos, lt_sub_iff_add_lt (a := ε / 18 * _), ← add_mul,
      ← lt_div_iff₀ (Base.legs_pos has).1, neg_div, mul_sub γ, Complex.sub_re]
    constructor <;> intro <;> linarith [this.1, this.2]
  choose u div concavity side using side
  have core w (same : w ^ 4 = b ^ 4) : ∃ r > 0, ∀ p κ x, HasLabel K (view (pr p).chain 1) κ x → ‖detAt x - w‖ < r → ‖yAt x‖ < r →
      ∀ γ, ‖γ‖ = 1 → ε / 18 * F.z p < pull S φ (u γ) p := by
    have e : ‖w‖ = ‖b‖ := by simpa using congrArg norm same
    obtain ⟨r, pr, near⟩ := Metric.continuousAt_iff.1 (continuousAt_sect (v := (w, 0)) (norm_pos_iff.1 (by linarith))) (ε / 18) (by positivity)
    refine ⟨min r (min y (‖b‖ - 2⁻¹)), by simpa using ⟨pr, py, big⟩, fun p κ x has det small => ?_⟩
    simp only [lt_min_iff] at det small
    replace near := @near (detAt x, ‖yAt x‖) (max_lt (by simpa [dist_eq_norm] using det.1) (by simpa using small.1))
    rw [dist_eq_norm, show sect (w, 0) = sect (b, 0) by simp only [sect, e, same]] at near
    exact fun γ one => (side γ has (by linarith [det.2.2, norm_le_insert (detAt x) w]) small.2.1.le).2 ((Complex.re_le_norm _).trans_lt (by rwa [norm_mul, one, one_mul]))
  refine ⟨_, ⟨fun p q (eq : (pr p).det = _) => by simp only [Pi.inf_apply, div _ eq], fun w same => (core w same).imp fun _ => .imp_right fun k p κ x a b c => ?_⟩,
    ((concavity 1).1.inf (concavity (-1)).1).inf ((concavity .I).1.inf (concavity (-.I)).1), (core b rfl).imp fun _ => .imp_right fun k U => or_iff_not_imp_right.2 fun none => ?_,
    min y (min 1 (ε / 3)), by positivity, fun {p κ x} has det small on => ?_⟩
  · have key γ one := (mul_nonneg (by positivity) (F.nonneg p)).trans_lt (k p κ x a b c γ one)
    simp [key]
  · have key γ (one : ‖γ‖ = 1 := by simp) : IsWellInside F U (pull S φ (u γ)) := (between_or_between_sub (a := ε / 18) U _ (by positivity)).resolve_right fun on =>
      none ⟨_, (concavity γ).2, on, fun a b c => sub_neg.2 (k _ _ _ a b c γ one)⟩
    exact ((key _).inf (key _)).inf ((key _).inf (key _))
  simp only [lt_min_iff, le_min_iff, Pi.inf_apply] at on small
  have key {γ} := (side γ has det.1 small.1).1
  refine root (detAt x, ‖yAt x‖) ⟨det, norm_nonneg _, small.2.1⟩ ?_
  generalize sect (detAt x, ‖yAt x‖) - sect (b, 0) = v at key
  grw [Complex.norm_le_abs_re_add_abs_im v, abs_le'.2 (by simpa using And.intro (key on.1.1) (key on.1.2) : v.re ≤ ε / 3 ∧ -v.re ≤ ε / 3),
    abs_le'.2 (by simpa using And.intro (key on.2.2) (key on.2.1) : v.im ≤ ε / 3 ∧ -v.im ≤ ε / 3)]
  linarith [small.2.2]

end FormsAsCovers.Infinity.True.Single
