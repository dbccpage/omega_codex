import Gln.GaussianModel.AllRanks.Zeta.ParabolicHaarMeasure
import Gln.GaussianModel.AllRanks.Zeta.DeterminantPeriods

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
open Function (uncurry)
open Module (finrank)

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {ν : Measure (GA (n + 1) E)} {F F' : Mat n (n + 1) E → ℂ} {f : GA n E → ℂ} {z : ℂ} {K : GA n E → GA (n + 1) E → ℝ≥0∞}

@[fun_prop] theorem measurable_parabolic {Z : Type} [MeasurableSpace Z] {d : Z → Idele E} {A : Z → GA n E} {x : Z → Fin n → Adele E} (p : Measurable d) (q : Measurable A)
    (r : Measurable x) : Measurable fun z => para (d z) (A z) (x z) := by
  have : Continuous fun q : Idele E × GA n E × (Fin n → Adele E) => para q.1 q.2.1 q.2.2 := continuous_parabolic₂ continuous_fst continuous_snd.fst continuous_snd.snd
  simpa only [Function.comp_def] using this.measurable.comp (p.prodMk (q.prodMk r))

def side (ν : Measure (GA (n + 1) E)) (K : GA n E → GA (n + 1) E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ h, ∫⁻ B, ∫⁻ X, (∫⁻ x, K (X * flip B) (para 1 (dual B) x * h)) ∂.haar ∂.haar ∂ν

theorem IsFlag.unfold (w : IsFlag ν) (m : Measurable (uncurry K)) (inv : ∀ g d A x h, K g (para d A x * h) = K g (para 1 A x * h))
    {ψ : GA n E → Idele E → ℝ≥0∞} (k : Measurable (uncurry ψ)) {I} (top : I ≠ ⊤) (e : ∀ g, ∫⁻ d, ψ g d ∂.haar = I) :
    ∫⁻ g, ∫⁻ h : GA (n + 1) E, ψ g h.det * K g h ∂.haar ∂.haar = I * side ν K := by
  have a : Measurable (uncurry fun g (h : GA (n + 1) E) => ψ g h.det * K g h) :=
    (k.comp (measurable_fst.prodMk (GeneralLinearGroup.continuous_det.measurable.comp measurable_snd))).mul m
  rw [lintegral_lintegral_swap a.aemeasurable, ← w.lintegral a.lintegral_prod_left, side, ← lintegral_const_mul' _ _ top]
  refine lintegral_congr fun h => ?_
  obtain ⟨L, a, q⟩ : ∃ L, Measurable (uncurry L) ∧ ∀ g (h : GA (n + 1) E), ψ g h.det * K g h = L g h := ⟨_, a, fun _ _ => rfl⟩
  have r (A x) : ∫⁻ d, ∫⁻ g, L g (para d A x * h) ∂.haar ∂.haar = I * ∫⁻ g, K g (para 1 A x * h) ∂.haar := by
    rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul' _ _ top]
    refine lintegral_congr fun g => ?_
    rw [← e g, ← lintegral_mul_const _ (by fun_prop), eq_comm, ← lintegral_mul_right_eq_self _ (A.det * h.det)]
    exact lintegral_congr fun d => by rw [← q, inv g d, map_mul, det_parabolic₂, mul_assoc]
  simp only [q]
  rw [lintegral_prod_symm _ (Measurable.lintegral_prod_right (by fun_prop)).aemeasurable]
  simp only [r]
  rw [lintegral_const_mul' _ _ top, lintegral_prod _ (Measurable.lintegral_prod_right (by fun_prop)).aemeasurable,
    preserving_dual.lintegral_map_equiv _ (.ofInvolutive dual dual_dual preserving_dual.measurable)]
  refine congrArg _ (lintegral_congr fun B => ?_)
  rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_mul_right_eq_self _ (flip B)]; rfl

theorem IsFlag.side_eq (w : IsFlag ν) {L} (m : Measurable (uncurry K)) (l : Measurable (uncurry L)) (p : ∀ g d A x h, K g (para d A x * h) = K g (para 1 A x * h))
    (q : ∀ g d A x h, L g (para d A x * h) = L g (para 1 A x * h)) (e : ∀ g h, K (flip g) (dual (para 1 g 0 * h)) = L g h) : side ν K = side ν L := by
  obtain ⟨C, c, o⟩ := exists_compact_mem_nhds (1 : Idele E)
  have k : Measurable (C.indicator (1 : Idele E → ℝ≥0∞)) := measurable_const.indicator c.measurableSet
  have i := lintegral_indicator_one (μ := .haar) c.measurableSet
  have top := (c.measure_lt_top (μ := .haar)).ne
  generalize C.indicator (1 : Idele E → ℝ≥0∞) = ψ at k i
  rw [← ENNReal.mul_right_inj (Measure.measure_pos_of_mem_nhds .haar o).ne' top, ← w.unfold m p (ψ := fun _ => ψ) (k.comp measurable_snd) top fun _ => i,
    ← w.unfold l q (ψ := fun g d => ψ (g.det * d)⁻¹) (k.comp ((GeneralLinearGroup.continuous_det.measurable.comp measurable_fst).mul measurable_snd).inv) top
      fun g => by rw [lintegral_mul_left_eq_self (ψ ·⁻¹), lintegral_inv_eq_self, i],
    preserving_flip.lintegral_map_equiv _ (.ofInvolutive flip flip_flip preserving_flip.measurable)]
  refine lintegral_congr fun g => ?_
  rw [preserving_dual.lintegral_map_equiv _ (.ofInvolutive dual dual_dual preserving_dual.measurable), ← lintegral_mul_left_eq_self _ (para 1 g 0)]
  refine lintegral_congr fun h => ?_
  rw [MeasurableEquiv.ofInvolutive_apply, MeasurableEquiv.ofInvolutive_apply, e, det_dual, map_mul, det_parabolic₂, one_mul]

variable (n E) in
abbrev Quad := GA (n + 1) E × GA n E × GA n E × (Fin n → Adele E)

def integrand (F F' : Mat n (n + 1) E → ℂ) (f : GA n E → ℂ) (t : Quad n E) : ℂ :=
  F' (join t.2.1.1 0 * (dual t.1).1) * F (join t.2.2.1.1 (t.2.2.1.1 *ᵥ t.2.2.2) * t.1.1) * f (t.2.2.1 * flip t.2.1)

theorem measurable_integrand (p : Continuous F) (q : Continuous F') (c : Continuous f) : Measurable (integrand F F' f) := by
  have v {k} := Units.continuous_val (M := Mat k k E)
  have X : Continuous fun t : Quad n E => t.2.2.1 := continuous_snd.snd.fst
  exact (((q.comp ((continuous_join (v.comp continuous_snd.fst) continuous_const).matrix_mul (v.comp continuous_dual.fst'))).mul
    (p.comp ((continuous_join (v.comp X) ((v.comp X).matrix_mulVec continuous_snd.snd.snd)).matrix_mul v.fst'))).mul
    (c.comp (X.mul (continuous_flip.comp continuous_snd.fst)))).measurable

theorem lintegral_quad [SFinite ν] {φ : Quad n E → ℝ≥0∞} (m : Measurable φ) :
    ∫⁻ t, φ t ∂ν.prod (.prod .haar (.prod .haar volume)) = ∫⁻ h, ∫⁻ B, ∫⁻ X, (∫⁻ x, φ (h, B, X, x)) ∂.haar ∂.haar ∂ν :=
  (lintegral_prod _ m.aemeasurable).trans <| lintegral_congr fun h => (lintegral_prod _ (by fun_prop)).trans <| lintegral_congr fun B => lintegral_prod _ (by fun_prop)

theorem IsFlag.integral_eq (w : IsFlag ν) (p : Continuous F) (q : Continuous F') (c : Continuous f) :
    ∫ t, integrand F F' f t ∂ν.prod (.prod .haar (.prod .haar volume)) = ∫ t, integrand F' F (fun g => f (flip g)) t ∂ν.prod (.prod .haar (.prod .haar volume)) := by
  have := w.finite
  have a := measurable_integrand p q c
  have b := measurable_integrand (f := fun g => f (flip g)) q p (c.comp continuous_flip)
  refine (identDistrib a b fun φ k => ?_).integral_eq
  let K (F F' : Mat n (n + 1) E → ℂ) (f : GA n E → ℂ) (g : GA n E) (h : GA (n + 1) E) := φ (F' (join (1 : Mat n n E) 0 * (dual h).1) * F (join g.1 0 * h.1) * f g)
  have v {k} := Units.continuous_val (M := Mat k k E)
  have m {F F' f} (p : Continuous F) (q : Continuous F') (c : Continuous f) : Measurable (uncurry (K F F' f)) :=
    k.comp (((q.comp (continuous_const.matrix_mul (v.comp continuous_dual.snd'))).mul (p.comp ((continuous_join v.fst' continuous_const).matrix_mul v.snd'))).mul c.fst').measurable
  have e (F F' f g d A x h) : K F F' f g (para d A x * h) = φ (F' (join (dual A).1 0 * (dual h).1) * F (join (g * A).1 ((g * A).1 *ᵥ x) * h.1) * f g) := by
    simp only [K, map_mul, Units.val_mul, ← Matrix.mul_assoc, join_mul_parabolic, join_mul_dual_parabolic, Matrix.one_mul]
  have o (B : GA n E) : flip B * dual B = 1 := inv_mul_cancel _
  have := w.side_eq (m p q c) (m q p (c.comp continuous_flip)) (by simp only [e, implies_true]) (by simp only [e, implies_true]) fun g h => by
    simp only [K, dual_dual]
    simp only [map_mul, Units.val_mul, ← Matrix.mul_assoc, join_mul_parabolic, join_mul_dual_parabolic, Matrix.one_mul, mulVec_zero, Function.comp]
    rw [← Units.val_mul, o, mul_comm (F' _)]; rfl
  refine (lintegral_quad (k.comp a)).trans (.trans ?_ (lintegral_quad (k.comp b)).symm)
  simpa only [side, e, mul_assoc _ (flip _), o, mul_one, dual_dual, Function.comp, integrand] using this

def pairing (ν : Measure (GA (n + 1) E)) (F F' : Mat n (n + 1) E → ℂ) (f : GA n E → ℂ) (z : ℂ) : ℂ :=
  ∫ h, ∫ B, power (z + 1) B * sect false F' (dual h) B.1 * ∫ X, power z X * sect true F h X.1 * f (X * flip B) ∂.haar ∂.haar ∂ν

variable [NeZero n] (w : IsFlag ν) (p : IsRapid F) (q : IsRapid F') (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (l : n < z.re)
include w p q c b l

theorem IsFlag.integrable : Integrable (integrand F F' fun g => power (z + 1) g * f g) (ν.prod (.prod .haar (.prod .haar volume))) := by
  have := w.finite
  have m := measurable_integrand (f := fun g => power (z + 1) g * f g) p.continuous q.continuous ((continuous_power _).mul c)
  obtain ⟨C, o, ae⟩ := w.compact
  obtain ⟨A, b⟩ := b
  obtain ⟨N, ne, p⟩ := exists_join_le p o
  obtain ⟨M, me, q⟩ := exists_sect_le q (o.image continuous_dual) false
  obtain ⟨k, i⟩ := integrable_major (E := E) ne l
  obtain ⟨k', j⟩ := integrable_major (E := E) me (l.trans (lt_add_one _))
  obtain ⟨e, int, pos, p⟩ := p k
  obtain ⟨D, d, q⟩ := q k'
  have := (norm_nonneg _).trans (b 1)
  refine ⟨m.aestronglyMeasurable, (lintegral_quad m.enorm).trans_lt <| (lintegral_mono_ae (ae.mono fun h u => ?_)).trans_lt <| lintegral_const_lt_top
    (ENNReal.mul_lt_top (j.const_mul (D * A)).lintegral_lt_top (ENNReal.mul_lt_top i.lintegral_lt_top int.lintegral_lt_top)).ne⟩
  rw [← lintegral_mul_const'' _ (j.const_mul _).1.aemeasurable.ennreal_ofReal]
  refine lintegral_mono fun B => ?_
  rw [← lintegral_mul_const'' _ i.1.aemeasurable.ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  have := major_nonneg N k X.1; have := major_nonneg M k' B.1
  rw [show exp (-z.re * detPos X) * major N k X.1 = exp (-(z.re + 1) * detPos X) * major N k X.1 * (detNorm X)⁻¹ by
      rw [detNorm_eq_exp, mul_right_comm, ← Real.exp_neg, ← Real.exp_add]; ring_nf,
    ENNReal.ofReal_mul (q := _⁻¹) (by positivity), mul_assoc (ENNReal.ofReal _), ← lintegral_mulVec, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_mul_le_of_le (norm_mul_le_of_le (q _ ⟨h, u, rfl⟩ B.1) (p h u X.1 (X.1 *ᵥ x))) (norm_mul_le_of_le le_rfl (b _))).trans_eq ?_)
  simp only [power_mul, power_flip, norm_mul, norm_power, Complex.add_re, Complex.one_re]; ring

theorem IsFlag.pairing_eq : pairing ν F F' f z = ∫ t, integrand F F' (fun g => power (z + 1) g * f g) t ∂ν.prod (.prod .haar (.prod .haar volume)) := by
  have := w.finite
  have i := w.integrable p q c b l
  rw [integral_prod _ i]
  refine integral_congr_ae (i.prod_right_ae.mono fun h i => .trans ?_ (integral_prod _ i).symm)
  refine integral_congr_ae (i.prod_right_ae.mono fun B i => .trans ?_ (integral_prod _ i).symm)
  simp only [integrand, integral_mul_const, integral_const_mul]
  rw [← integral_const_mul]
  refine congrArg _ (funext fun X => ?_)
  have := power_add (z + 1) (-1) X
  rw [add_neg_cancel_right] at this
  rw [integral_mulVec fun v => F (join X.1 v * h.1)]
  simp only [sect, face, ite_true, Bool.false_eq_true, ite_false, this, power_mul, power_flip]; ring

theorem IsFlag.exchange : pairing ν F F' f z = pairing ν F' F (fun g => f (flip g)) z := by
  rw [w.pairing_eq p q c b l, w.pairing_eq (f := fun g => f (flip g)) q p (c.comp continuous_flip) (b.imp fun _ b _ => b _) l,
    w.integral_eq (f := fun g => power (z + 1) g * f g) p.continuous q.continuous ((continuous_power _).mul c)]
  simp only [power_flip]

end Grand.Jacquet
