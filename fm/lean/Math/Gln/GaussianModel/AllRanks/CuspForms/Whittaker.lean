import Gln.GaussianModel.AllRanks.CuspForms.Operations
import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.MeanSquare
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ENNReal Pointwise
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

namespace Bessel

theorem rapid_uniform {F : (Fin n × Fin n → Adele E) → ℂ} (r : Rapid F) {C : Set (GA n E)} (c : IsCompact C) (g : GA n E) :
    ∃ N ≠ 0, ∀ k, ∃ A ≥ 0, ∀ a y, ∀ c ∈ C, ‖F fun p => (g⁻¹ * (diagGL a * upper y * c) : GA n E) p.1 p.2‖ ≤
      A * ((∏ i, envelope N k (a i).1) * ∏ p : Above n, envelope N k ((a p.1.1).1 * y p)) := by
  obtain ⟨Z, z, mem⟩ := exists_entries (c.inv.insert g)
  obtain ⟨N, ne, h⟩ := r.uniform (Fin n ⊕ Above n) ((z.mul z).insert 0)
  refine ⟨N, ne, fun k => (h k).imp fun A ⟨p, h⟩ => ⟨p, fun a y c o => ?_⟩⟩
  let e : Fin n ⊕ Above n → Fin n × Fin n := Sum.elim (fun i => (i, i)) Subtype.val
  refine (h _ (fun j => (diagGL a * upper y) (e j).1 (e j).2) fun j => ⟨fun p => g (e j).1 p.1 * c⁻¹ p.2 (e j).2,
    fun p => .inr (Set.mul_mem_mul (mem _ (.inl rfl) ..) (mem _ (.inr (Set.inv_mem_inv.2 o)) ..)), .inl ?_⟩).trans_eq ?_
  · generalize diagGL a * upper y = X
    rw [sub_eq_zero]
    conv_lhs => rw [show X = g * (g⁻¹ * (X * c) * c⁻¹) by group]
    generalize g⁻¹ * (X * c) = Y
    simp only [Units.val_mul, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]
  · simp only [Fintype.prod_sum_type, diagGL_upper_apply, e, Sum.elim_inl, Sum.elim_inr, upper_self, mul_one,
      show ∀ p : Above n, upper y p.1.1 p.1.2 = y p from congrFun (entries_upper y)]

theorem lintegral_envelopes {ι : Type} [Fintype ι] {N k : ℕ} (ne : N ≠ 0) (l : Module.finrank ℚ E < k) : ∃ B ≠ ⊤, ∀ a : ι → Idele E,
    ∫⁻ y : ι → Adele E, .ofReal (∏ i, envelope N k ((a i).1 * y i)) = B * .ofReal (-∑ i, (inorm (a i)).log).exp := by
  refine ⟨.ofReal ((∫ x : Adele E, envelope N k x) ^ Fintype.card ι), by simp, fun a => ?_⟩
  have (t : Idele E) : Integrable fun x => envelope N k (t.1 * x) := ((embedding_idele_mul t).integrable_map_iff (g := envelope N k)).1 (by
    rw [map_idele_mul]; exact (integrable_envelope ne (by simpa)).smul_measure (by simp))
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume) (Integrable.fintype_prod fun i => this (a i)) (.of_forall fun _ => Finset.prod_nonneg fun _ _ => envelope_nonneg),
    integral_fintype_prod_volume_eq_prod fun i x => envelope N k ((a i).1 * x), ← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  simp only [integral_idele_mul, smul_eq_mul, Finset.prod_mul_distrib]
  simp [Real.exp_neg, Real.exp_sum, Real.exp_log (inorm_pos _), mul_comm]

def modulus (t : Fin (n + 1) → ℝ) : ℝ := ∑ l ∈ .Iio (.last n), ∑ i, if i < l then t i - t l else 0

theorem modulus_eq (t : Fin (n + 1) → ℝ) : modulus t = 2 * ∑ p : Above (n + 1), t p.1.1 - (n + 1) * (∑ i, t i - t (.last n)) := by
  have a : modulus t + ∑ i, (t i - t (.last n)) = ∑ l, ∑ i, if i < l then t i - t l else 0 := by
    rw [← Finset.sum_erase_add _ (fun l => ∑ i, _) (Finset.mem_univ (Fin.last n)), modulus]
    congr 2 <;> ext i <;> simp +contextual [Fin.lt_last_iff_ne_last, eq_ite_iff, em, Fin.exists_castSucc_eq]
  have b : ∑ p : Above (n + 1), t p.1.1 = ∑ l, ∑ i, if l < i then t l else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; exact (Finset.sum_subtype _ (by simp) (t ∘ Prod.fst)).symm
  have c : ∑ l, ∑ i, ((if i < l then t i - t l else 0) + t l) = ∑ l, ∑ i, ((if l < i then t l else 0) + (if i < l then t i else 0) + if i = l then t l else 0) :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by grind
  simp only [Finset.sum_add_distrib, ← a, ← b, ← b.trans Finset.sum_comm] at c
  simp [← Finset.mul_sum] at c
  linarith

variable {f : GA (n + 1) E → ℂ} {C : Set (GA (n + 1) E)} {F : (Fin (n + 1) × Fin (n + 1) → Adele E) → ℂ}

theorem lintegral_norm (cusp : IsCusp f) (c : IsCompact C) : ∃ B ≠ ⊤, ∀ a,
    ∫⁻ g in C, ‖whittaker 1 f (diagGL a * g)‖ₑ ∂.haar ≤ B * .ofReal (modulus (fun i => (inorm (a i)).log) / 2).exp := by
  obtain ⟨B, ne, b⟩ := lintegral_square cusp c
  refine ⟨Measure.haar C + B, ENNReal.add_ne_top.2 ⟨c.measure_ne_top, ne⟩, fun a => ?_⟩
  have e : ∏ l ∈ .Iio (.last n), (detNorm (ratios l a))⁻¹ = (modulus (fun i => (inorm (a i)).log) / 2).exp ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
    simp only [modulus, Real.exp_sum, detNorm_apply, ratios, det_diagGL, map_prod, ← Finset.prod_inv_distrib]
    congr! 2; split_ifs <;> simp [Real.exp_sub, Real.exp_log (inorm_pos _)]
  replace b := b a
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => inv_nonneg.2 (detNorm_pos _).le, e] at b
  have p := (modulus (fun i => (inorm (a i)).log) / 2).exp_pos
  generalize Real.exp _ = x at p b ⊢
  have (z : ℂ) : ‖z‖ₑ ≤ .ofReal x + ‖z‖ₑ ^ 2 * .ofReal x⁻¹ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add p.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by field_simp; nlinarith [sq_nonneg (‖z‖ - x), norm_nonneg z])
  refine (lintegral_mono fun g => this _).trans ?_
  grw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_mul_const' _ _ (by simp), b, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), sq,
    mul_inv_cancel_right₀ p.ne', mul_comm, add_mul]

theorem lintegral_piece (cusp : IsCusp f) (r : Rapid F) (c : IsCompact C) (σ : ℝ) (g : GA (n + 1) E) : ∃ N ≠ 0, ∀ k > Module.finrank ℚ E, ∃ B ≠ ⊤, ∀ a,
    ∫⁻ h in {h | ∃ y, ∃ c ∈ C, diagGL a * upper y * c = h},
      .ofReal (‖F fun p => (g⁻¹ * h) p.1 p.2‖ * detNorm h ^ (σ + n / 2)) * ‖whittaker 1 f h‖ₑ ∂.haar ≤
    B * .ofReal (∏ i, envelope N k (a i).1 * inorm (a i) ^ (σ - 1 / 2 + if i = .last n then (n + 1 : ℝ) / 2 else 0)) := by
  obtain ⟨K, cpt, near⟩ := exists_compact_mem_nhds (0 : Above (n + 1) → Adele E)
  have d := (cpt.image continuous_upper).inv.mul c
  have pos := (Measure.measure_pos_of_mem_nhds volume near).ne'
  obtain ⟨N, ne, h⟩ := rapid_uniform r d g
  refine ⟨N, ne, fun k l => ?_⟩
  obtain ⟨A, p, h⟩ := h k
  obtain ⟨B, fin, mean⟩ := lintegral_norm cusp d
  obtain ⟨I, fin', env⟩ := lintegral_envelopes (E := E) (ι := Above (n + 1)) ne l
  have cont := (continuous_detNorm (n := n + 1) (E := E)).rpow_const (p := σ + n / 2) fun _ => .inl (detNorm_ne_zero _)
  obtain ⟨D, le⟩ := d.bddAbove_image cont.continuousOn
  refine ⟨.ofReal A * .ofReal D * I * B / volume K, ENNReal.div_ne_top (by finiteness) pos, fun a => ?_⟩
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl pos) (.inl cpt.measure_ne_top)]
  refine (lintegral_le_thick volume (continuous_upper.const_mul (diagGL a)).measurable d.measurableSet
    (((r.1.comp' (continuous_pi fun p => (Units.continuous_val.comp' (continuous_const_mul g⁻¹)).matrix_elem p.1 p.2)).norm.fun_mul
      cont).measurable.ennreal_ofReal.fun_mul (continuous_whittaker cusp.1).measurable.enorm) ?_).trans ?_
  · rintro _ ⟨y, c, o, rfl⟩
    refine le_trans ?_ ((measurePreserving_unipotentMul_left y).measure_preimage_le _)
    refine measure_mono fun z m => ⟨(upper z)⁻¹, Set.inv_mem_inv.2 ⟨z, m, rfl⟩, c, o, ?_⟩
    simp only [upper_unipotentMul]; group
  have nonneg {ι : Type} [Fintype ι] (x : ι → Adele E) : 0 ≤ ∏ i, envelope N k (x i) := Finset.prod_nonneg fun _ _ => envelope_nonneg
  have q := Real.rpow_nonneg (detNorm_pos (diagGL a)).le (σ + n / 2)
  let M := ENNReal.ofReal A * .ofReal D * .ofReal (∏ i, envelope N k (a i).1) * .ofReal (detNorm (diagGL a) ^ (σ + n / 2))
  have top : M ≠ ⊤ := by simp only [M]; finiteness
  refine (setLIntegral_mono' d.measurableSet fun c o => lintegral_mono
    (g := fun y : Above (n + 1) → Adele E => M * (‖whittaker 1 f (diagGL a * c)‖ₑ * .ofReal (∏ p : Above (n + 1), envelope N k ((a p.1.1).1 * y p)))) fun y => ?_).trans ?_
  · obtain ⟨z, e⟩ := diagGL_mul_upper a y
    beta_reduce
    rw [show ‖whittaker 1 f (diagGL a * upper y * c)‖ₑ = ‖whittaker 1 f (diagGL a * c)‖ₑ by
      rw [e, mul_assoc, whittaker_upper cusp.left, enorm_mul, ← ofReal_norm (adeleClassCharacter 1 (simple z)), norm_additiveCharacter₄]; simp, map_mul, map_mul, detNorm_upper, mul_one,
      Real.mul_rpow (detNorm_pos _).le (detNorm_pos _).le, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul q]
    grw [h a y c o, le (Set.mem_image_of_mem _ o), ENNReal.ofReal_mul p, ENNReal.ofReal_mul (nonneg _)]
    exact le_of_eq (by ring)
  simp only [lintegral_const_mul' _ _ top, lintegral_const_mul' _ _ enorm_ne_top, env]
  grw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top fin' ENNReal.ofReal_ne_top), mean a]
  have : ∏ i, inorm (a i) ^ (σ - 1 / 2 + if i = .last n then (n + 1 : ℝ) / 2 else 0) = detNorm (diagGL a) ^ (σ + n / 2) *
      ((modulus (fun i => (inorm (a i)).log) / 2).exp * (-∑ p : Above (n + 1), (inorm (a p.1.1)).log).exp) := by
    simp only [detNorm_apply, Real.rpow_def_of_pos (inorm_pos _), ← Real.exp_sum, ← Real.exp_add]
    rw [det_diagGL, map_prod, Real.log_prod fun _ _ => (inorm_pos _).ne', modulus_eq]
    simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  rw [Finset.prod_mul_distrib, this, ENNReal.ofReal_mul (nonneg _), ENNReal.ofReal_mul q, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact le_of_eq (by ring)

theorem lintegral_lt_top (cusp : IsCusp f) (r : Rapid F) (S : Finset (Place E)) {σ : ℝ} (l : 1 / 2 < σ) (g : GA (n + 1) E) :
    ∫⁻ h in unitsOff (n + 1) S, .ofReal (‖F fun p => (g⁻¹ * h) p.1 p.2‖ * detNorm h ^ (σ + n / 2)) * ‖whittaker 1 f h‖ₑ ∂.haar < ⊤ := by
  obtain ⟨C, c, cover⟩ := exists_cover (n + 1) E
  obtain ⟨N, ne, h⟩ := lintegral_piece cusp r c σ g
  have := n.cast_nonneg (α := ℝ)
  obtain ⟨k, big, sum⟩ := ((eventually_gt_atTop (Module.finrank ℚ E)).and (eventually_all.2 fun i =>
    summable_shell S (ε := σ - 1 / 2 + if i = Fin.last n then (n + 1 : ℝ) / 2 else 0) ne (by split_ifs <;> linarith))).exists
  obtain ⟨B, fin, b⟩ := h k big
  have p (x : Idele E) (ε : ℝ) : 0 ≤ envelope N k x.1 * inorm x ^ ε := mul_nonneg envelope_nonneg (Real.rpow_nonneg (inorm_pos _).le _)
  refine (((lintegral_mono_set fun h m => Set.mem_iUnion.2 (cover S h m)).trans (lintegral_iUnion_le
    (fun m : _ → InfinitePlace E ⊕ S → ℤ => {h | ∃ y, ∃ c ∈ C, diagGL (fun i => shell (m i)) * upper y * c = h}) _)).trans (ENNReal.tsum_le_tsum fun m => b _)).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top fin.lt_top (summable_pi (fun _ _ => p ..) sum).tsum_ofReal_lt_top

end Bessel

variable [NeZero n] {f : GA n E → ℂ}

theorem IsCusp.eq_zero_of_whittaker (c : IsCusp f) (z : ∀ g, whittaker 1 f g = 0) : f = 0 :=
  by_contra fun ne => Whittaker.whittaker_ne (isCuspForm_iff.2 ⟨ne, c⟩) one_ne_zero (funext z)

theorem IsCusp.integrable_whittaker (c : IsCusp f) {F : (Fin n × Fin n → Adele E) → ℂ} (r : Rapid F) (S : Finset (Place E)) {s : ℂ} (l : 1 / 2 < s.re) (g) :
    IntegrableOn (fun h : GA n E => F (fun p => h p.1 p.2) * whittaker 1 f (g * h) * (detNorm h : ℂ) ^ (s + (n - 1) / 2)) (unitsOff n S) .haar := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  obtain ⟨T, m, sub⟩ := ((eventually_unitsOff g).and (eventually_ge_atTop S)).exists
  refine ⟨(((r.1.comp' (continuous_pi fun p => Units.continuous_val.matrix_elem p.1 p.2)).fun_mul
    ((continuous_whittaker c.1).comp' (continuous_const_mul g))).fun_mul (by simp only [detNorm_cpow]; fun_prop)).aestronglyMeasurable, ?_⟩
  have := Bessel.lintegral_lt_top c r T l g
  rw [← (measurePreserving_mul_left .haar g).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft g)] at this
  have p := Real.rpow_pos_of_pos (detNorm_pos g) (s.re + n / 2)
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top this.ne ?_) (ENNReal.ofReal_pos.2 p).ne'
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono' (Measure.restrict_mono (fun h o => mul_mem m (unitsOff_mono sub o)) le_rfl) fun h => le_of_eq ?_
  beta_reduce
  rw [inv_mul_cancel_left, map_mul, Real.mul_rpow (detNorm_pos _).le (detNorm_pos _).le, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul p.le, enorm_mul,
    enorm_mul, ofReal_norm, ← ofReal_norm (_ ^ _), Complex.norm_cpow_eq_rpow_re_of_pos (detNorm_pos _),
    show (s + (((n + 1 : ℕ) : ℂ) - 1) / 2).re = s.re + n / 2 by simp]
  ring

end Grand.Cusp
