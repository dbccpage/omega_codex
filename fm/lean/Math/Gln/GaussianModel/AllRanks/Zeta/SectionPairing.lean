import Gln.GaussianModel.AllRanks.Zeta.ConstantTermCancellation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Grand.Zeta (moment Fast)
open Module (finrank)

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {ι Y : Type} [MeasurableSpace Y] {μ : Measure Y} {F : ι → Mat n (n + 1) E → ℂ} {f : GA n E → ℂ} {C : Set (GA (n + 1) E)} {σ τ : ℝ}
  {Θ : GA (n + 1) E → ℂ} {h : Y → GA (n + 1) E} {φ : Y → ℂ → GA n E → ℂ} {i : Bool} {j : ℕ} {z : ℂ}

variable (n E) in
abbrev sites : Measure (Site n E) := volume.prod (fibre n E)

def weight (i : Bool) (j : ℕ) (z : ℂ) (f : GA n E → ℂ) (t : Site n E) : ℂ := t.1 ^ j * Complex.exp ((z + i.toNat) * t.1) * f (point t)

structure Probe (μ : Measure Y) (h : Y → GA (n + 1) E) (φ : Y → ℂ → GA n E → ℂ) : Prop where
  finite : IsFiniteMeasure μ
  measurable : Measurable h
  compact : ∃ C, IsCompact C ∧ ∀ᵐ y ∂μ, h y ∈ C
  joint (z : ℂ) : Measurable fun p : Y × GA n E => φ p.1 z p.2
  cusp (y) (z : ℂ) : IsCusp (φ y z)
  decays (y) (z : ℂ) : Decays (φ y z)
  differentiable (y g) : Differentiable ℂ (φ y · g)
  bound (R : ℝ) (K : ℕ) : ∃ A, ∀ᵐ y ∂μ, ∀ z, ‖z‖ ≤ R → ∀ g, height g ^ K * ‖φ y z g‖ ≤ A

theorem integrable_sites (B : ℝ) : Integrable (fun t : Site n E => B * exp (-|t.1|)) (sites n E) := (Zeta.integrable_exp_neg_abs.const_mul B).comp_fst _

theorem continuous_weight (c : Continuous f) : Continuous (weight i j z f) := by unfold weight; fun_prop

theorem moment_average {h} (int : Integrable (fun t => weight i j z f t * Θ (above i t * h)) (sites n E)) :
    moment (average i Θ h f) j z = ∫ t, weight i j z f t * Θ (above i t * h) ∂sites n E := by
  simp only [integral_prod _ int, moment, average, smul_eq_mul, ← integral_const_mul]
  simp only [weight, add_mul, Complex.exp_add, mul_assoc]

namespace Probe

variable (p : Probe μ h φ)
include p

theorem measurable_weight : Measurable fun q : Y × Site n E => weight i j z (φ q.1 z) q.2 :=
  .mul (by fun_prop) ((p.joint z).comp (measurable_fst.prodMk (measurable_point.comp measurable_snd)))

theorem measurable_comp (c : Continuous Θ) : Measurable fun q : Y × Site n E => Θ (above i q.2 * h q.1) :=
  c.measurable.comp (((measurable_above i).comp measurable_snd).mul (p.measurable.comp measurable_fst))

theorem fubini (int : Integrable (fun q : Y × Site n E => weight i j z (φ q.1 z) q.2 * Θ (above i q.2 * h q.1)) (μ.prod (sites n E))) :
    Integrable (fun y => moment (average i Θ (h y) (φ y z)) j z) μ ∧
      ∫ y, moment (average i Θ (h y) (φ y z)) j z ∂μ = ∫ q, weight i j z (φ q.1 z) q.2 * Θ (above i q.2 * h q.1) ∂μ.prod (sites n E) :=
  have := p.finite
  have e := int.prod_right_ae.mono fun y k => (moment_average (f := φ y z) (h := h y) k).symm
  ⟨int.integral_prod_left.congr e, ((integral_prod _ int).trans (integral_congr_ae e)).symm⟩

end Probe

variable [NeZero n]

theorem Grade.two {a : GA (n + 1) E → ℝ≥0∞} (p : Grade σ a) (q : Grade τ a) (c : IsCompact C) : ∃ (K : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ i t, ∀ h ∈ C, ∀ (j : ℕ) (z : ℂ),
    σ * ((n + 1) / n) + j + 2 ≤ -z.re → -z.re + j + 1 ≤ τ * ((n + 1) / n) → ∀ f A, (∀ g, height g ^ K * ‖f g‖ ≤ A) →
      ‖Jacquet.weight i j z f t‖ₑ * a (above i t * h) ≤ .ofReal (A * B * exp (-|t.1|)) := by
  obtain ⟨K, ⟨B, b, p⟩, D, d, q⟩ := ((p.site c).and (q.site c)).exists
  refine ⟨K, max B D, by positivity, fun i t h m j z l r f A k => ?_⟩
  have pos : 0 ≤ A := le_trans (by have := height_pos (n := n) (E := E) 1; positivity) (k 1)
  have w : ‖(t.1 : ℂ) ^ j * Complex.exp ((z + i.toNat) * t.1)‖ ≤ exp (j * |t.1| + (z.re + i.toNat) * t.1) := by
    rw [Real.exp_add, Real.exp_nat_mul]
    refine norm_mul_le_of_le ?_ (by simp [Complex.norm_exp])
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; gcongr; linarith [Real.add_one_le_exp |t.1|]
  have o : (i.toNat : ℝ) ≤ 1 := mod_cast i.toNat_le
  grw [Jacquet.weight, enorm_mul, mul_assoc, ← ofReal_norm, w]
  obtain s | s := le_total 0 t.1
  · grw [p i t h m _ A (k _), ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.exp_add, ← le_max_left, abs_of_nonneg s]
    gcongr; nlinarith
  · grw [q i t h m _ A (k _), ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.exp_add, ← le_max_right, abs_of_nonpos s]
    gcongr; nlinarith [i.toNat.cast_nonneg (α := ℝ)]

theorem Probe.tsum_eq [Countable ι] (two : 2 ≤ n) (p : Probe μ h φ) (a : IsHalf atBot F) (i) : ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
    (∀ U, Integrable (fun y => zeta (sect i (F U) (h y)) (φ y z) z) μ) ∧
      ∑' U, ∫ y, zeta (sect i (F U) (h y)) (φ y z) z ∂μ = ∫ y, moment (periods i F (h y) (φ y z)) 0 z ∂μ := by
  have := p.finite
  obtain ⟨τ, t⟩ := a.grade.exists
  refine ⟨1 - τ * ((n + 1) / n), fun z l => ?_⟩
  obtain ⟨σ, r, s⟩ := frequently_atBot.1 a.grade ((-z.re - 2) / ((n + 1) / n))
  rw [le_div_iff₀ (by positivity)] at r
  obtain ⟨C, c, m⟩ := p.compact
  obtain ⟨K, B, -, b⟩ := s.two t c
  obtain ⟨A, k⟩ := p.bound ‖z‖ K
  have fin : ∫⁻ q, ‖weight i 0 z (φ q.1 z) q.2‖ₑ * ∑' U, ‖thetaSum (F U) (above i q.2 * h q.1)‖ₑ ∂μ.prod (sites n E) < ⊤ :=
    (lintegral_mono_ae ((Measure.quasiMeasurePreserving_fst.ae (m.and k)).mono fun q o =>
      b i q.2 _ o.1 0 z (by simp; linarith) (by simp; linarith) _ A (o.2 z le_rfl))).trans_lt ((integrable_sites (A * B)).comp_snd μ).lintegral_lt_top
  have meas (U) := p.measurable_comp (i := i) (mild_thetaSum (a.1 U).rapid).1
  have each (U) := p.fubini (i := i) (j := 0) (z := z) (Θ := thetaSum (F U)) ⟨(p.measurable_weight.mul (meas U)).aestronglyMeasurable,
    (lintegral_mono fun q => (enorm_mul ..).trans_le (mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun U => ‖thetaSum (F U) _‖ₑ) U))).trans_lt fin⟩
  simp only [zeta_eq_moment two (p.cusp _ _) (p.decays _ _) (bruhat_sect (a.1 _) _ _), period_sect two (a.1 _) (p.cusp _ _) (p.decays _ _),
    a.periods_eq two (p.cusp _ _) (p.decays _ _), each, implies_true, true_and]
  exact (tsum_integral p.measurable_weight meas fin).trans (p.fubini (Θ := total F) (Edge.integrable_tsum p.measurable_weight meas fin)).2.symm

variable (g : ∀ σ, Grade σ (‖Θ ·‖ₑ))
include g

theorem weight_le (c : IsCompact C) (R : ℝ) (j) : ∃ (K : ℕ) (B : ℝ), ∀ i t, ∀ h ∈ C, ∀ z, ‖z‖ ≤ R → ∀ f A, (∀ g, height g ^ K * ‖f g‖ ≤ A) →
    ‖weight i j z f t * Θ (above i t * h)‖ ≤ A * B * exp (-|t.1|) := by
  obtain ⟨K, B, p, b⟩ := (g ((-R - j - 2) / ((n + 1) / n))).two (g ((R + j + 1) / ((n + 1) / n))) c
  have := NeZero.pos n
  simp only [div_mul_cancel₀ _ (show ((n + 1) / n : ℝ) ≠ 0 by positivity), ← enorm_mul] at b
  refine ⟨K, B, fun i t h m z l f A k => ?_⟩
  have r := abs_le.1 ((Complex.abs_re_le_norm z).trans l)
  have pos : 0 ≤ A := le_trans (by have := height_pos (n := n) (E := E) 1; positivity) (k 1)
  exact norm_le_of_enorm (by positivity) (b i t h m j z (by linarith) (by linarith) f A k)

variable (e : Continuous Θ)
include e

theorem continuous_moment (c : Continuous f) (d : Decays f) (i j z) : Continuous fun h => moment (average i Θ h f) j z := continuous_iff_continuousAt.2 fun h => by
  obtain ⟨C, k, m⟩ := exists_compact_mem_nhds h
  obtain ⟨K, B, b⟩ := weight_le g k ‖z‖ j
  obtain ⟨A, d⟩ := d K
  have meas (h) : AEStronglyMeasurable (fun t => weight i j z f t * Θ (above i t * h)) (sites n E) :=
    ((continuous_weight c).mul (e.comp ((continuous_above i).mul_const h))).aestronglyMeasurable
  have l := Eventually.mono m fun h m => ae_of_all (sites n E) fun t => b i t h m z le_rfl f A d
  exact (continuousAt_of_dominated (.of_forall meas) l (integrable_sites _) (.of_forall fun _ => ((e.comp (continuous_const_mul _)).const_mul _).continuousAt)).congr
    (l.mono fun h l => (moment_average ((integrable_sites _).mono' (meas h) l)).symm)

namespace Probe

variable (p : Probe μ h φ)
include p

omit e in
theorem ae_le (R : ℝ) (i j) : ∃ b, Integrable b (μ.prod (sites n E)) ∧
    ∀ᵐ q ∂μ.prod (sites n E), ∀ z, ‖z‖ ≤ R → ‖weight i j z (φ q.1 z) q.2 * Θ (above i q.2 * h q.1)‖ ≤ b q :=
  have := p.finite; have ⟨_, c, m⟩ := p.compact; have ⟨K, B, b⟩ := weight_le g c R j; have ⟨A, k⟩ := p.bound R K
  ⟨_, (integrable_sites (A * B)).comp_snd μ, (Measure.quasiMeasurePreserving_fst.ae (m.and k)).mono fun q o z l => b i q.2 _ o.1 z l _ A (o.2 z l)⟩

theorem integrable (i j z) : Integrable (fun q : Y × Site n E => weight i j z (φ q.1 z) q.2 * Θ (above i q.2 * h q.1)) (μ.prod (sites n E)) :=
  have ⟨_, int, l⟩ := p.ae_le g ‖z‖ i j; int.mono' (p.measurable_weight.mul (p.measurable_comp e)).aestronglyMeasurable (l.mono fun _ l => l z le_rfl)

theorem dominated (i z) : Dominated (fun (q : Y × Site n E) z => weight i 0 z (φ q.1 z) q.2 * Θ (above i q.2 * h q.1)) (μ.prod (sites n E)) z where
  measurable w := (p.integrable g e i 0 w).1
  differentiable q := by have := p.differentiable q.1 (point q.2); unfold weight; fun_prop
  bound := have ⟨b, int, l⟩ := p.ae_le g (‖z‖ + 1) i 0; ⟨1, one_pos, b, int, l.mono fun _ l w m => l w (norm_lt_of_mem_ball m).le⟩

theorem entire (i) : Differentiable ℂ fun z => ∫ y, moment (average i Θ (h y) (φ y z)) 0 z ∂μ := by
  simpa only [fun z => (p.fubini (p.integrable g e i 0 z)).2] using differentiable_integral (p.dominated g e i)

theorem le_order (i) {o : ℕ} (l : ∀ y g, o ≤ analyticOrderAt (φ y · g) z) : o ≤ analyticOrderAt (fun z => ∫ y, moment (average i Θ (h y) (φ y z)) 0 z ∂μ) z := by
  simp only [fun z => (p.fubini (p.integrable g e i 0 z)).2]
  refine le_order_integral (p.dominated g e i) fun q => (l q.1 (point q.2)).trans ?_
  simp only [weight, mul_right_comm _ _ (Θ _)]
  exact le_order_mul (by fun_prop) ((p.differentiable _ _).analyticAt z)

omit p in
theorem iteratedDeriv_eq {φ : Y → GA n E → ℂ} (p : Probe μ h fun y _ => φ y) (i j z) :
    iteratedDeriv j (fun z => ∫ y, moment (average i Θ (h y) (φ y)) 0 z ∂μ) z = ∫ y, moment (average i Θ (h y) (φ y)) j z ∂μ := by
  simp only [fun j z => (p.fubini (p.integrable g e i j z)).2, iteratedDeriv_integral (p.dominated g e i)]
  congr 1; ext q
  simp only [weight, pow_zero, one_mul, add_mul, Complex.exp_add, iteratedDeriv_mul_const_field, mul_comm _ (q.2.1 : ℂ), mul_add, iteratedDeriv_cexp_const_mul]
  ring

end Grand.Jacquet.Probe
