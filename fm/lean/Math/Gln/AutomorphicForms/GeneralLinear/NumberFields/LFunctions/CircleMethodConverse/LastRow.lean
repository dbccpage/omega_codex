import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.MajorArcCharacters

noncomputable section
namespace GeneralLinearForms.Arcs.LastRowEstimate
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open TwistedChainBound MajorArcs

lemma ch_global_mul_eq_psi_lastRow (γ : GL (Fin (n + 1)) E) (g : GA (n + 1) E) (y : Fin (n + 1) → Adele E) :
    ch (g⁻¹.1 *ᵥ y) (global γ * g) = psi (rat (γ.1 (.last n)) ⬝ᵥ y) := by
  rw [← majorArcChar_mul_right, mul_inv_cancel_right]; rfl

lemma tw_eq (D : Data E n) (a : ℕ → Place E → ℂ) (g : GA (n + 1) E) (y : Fin (n + 1) → Adele E) :
    D.twisted a (g⁻¹.1 *ᵥ y) g = ∑' γ, D.chain a (n + 1) (global γ * g) * psi (rat (γ.1 (.last n)) ⬝ᵥ y) :=
  tsum_congr fun γ => congrArg _ (ch_global_mul_eq_psi_lastRow γ g y)

lemma rows_eq (D : Data E n) (a : ℕ → Place E → ℂ) (N : Nice (D.chain a (n + 1))) (g : GA (n + 1) E) :
    D.rows a n g = ∫ y, D.twisted a (g⁻¹.1 *ᵥ y) g * psi (-(rat ((1 : GL (Fin (n + 1)) E).1 (.last n)) ⬝ᵥ y)) ∂cell E (Fin (n + 1)) := by
  obtain ⟨s, hs⟩ := N.finite (isCompact_singleton (x := g))
  have h := hs g rfl
  simp only [tw_eq, Data.rows]
  rw [tsum_eq_sum (s := s) fun γ hγ => by simp [h γ hγ]]
  have : ∀ y : Fin (n + 1) → Adele E, ∑' γ, D.chain a (n + 1) (global γ * g) * psi (rat (γ.1 (.last n)) ⬝ᵥ y) =
      ∑ γ ∈ s, D.chain a (n + 1) (global γ * g) * psi (rat (γ.1 (.last n)) ⬝ᵥ y) := fun y => tsum_eq_sum fun γ hγ => by simp [h γ hγ]
  simp only [this, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ fun γ _ => integrable_cell (by fun_prop)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_const_mul, integral_cell_psi, mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun e => funext fun l => e _ l le_rfl l.le_last, fun e i l hi _ => ?_⟩ rfl rfl
  obtain rfl : i = .last n := le_antisymm i.le_last hi
  exact congrFun e l

lemma meas_arc (M : ℝ) : MeasurableSet (arc M : Set (Fin r → Adele E)) := by
  have := GaussianFoundations.Ideles.countable E
  have : (arc M : Set (Fin r → Adele E)) = ⋃ c : E, ⋃ (_ : c ≠ 0), ⋃ (_ : algebraMap E _ c ∈ cube E M), ⋂ i,
      (fun y => algebraMap E _ c * y i) ⁻¹' cube E M := by
    ext y; simp [arc, and_left_comm]
  rw [this]
  exact .iUnion fun c => .iUnion fun _ => .iUnion fun _ => .iInter fun i => (isCompact_cube.isClosed.preimage (by fun_prop)).measurableSet

lemma rows_le (D : Data E n) (a : ℕ → Place E → ℂ) (N : Nice (D.chain a (n + 1))) (c : Continuous (Function.uncurry (D.twisted a)))
    (g : GA (n + 1) E) (M : ℝ) (h : ∀ y : Fin (n + 1) → Adele E, ∃ t : Fin (n + 1) → E, g⁻¹.1 *ᵥ (y + rat t) ∈ arc (E := E) M) :
    ‖D.rows a n g‖ₑ ≤ .ofReal (Real.exp (-detPos g)) * ∫⁻ y in arc M, ‖D.twisted a y g‖ₑ := by
  have := GaussianFoundations.Ideles.countable E
  let G : (Fin (n + 1) → Adele E) → ℝ≥0∞ := (arc M).indicator fun y => ‖D.twisted a y g‖ₑ
  have mG : Measurable G := (c.uncurry_right g).enorm.measurable.indicator (meas_arc M)
  rw [rows_eq D a N, ← lintegral_indicator (meas_arc M), ← detNorm_eq_exp, ← inv_inv (detNorm g), ← detNorm_inv, ← lintegral_mulVec,
    ← Constant.tsum_lintegral_cell, ← lintegral_tsum (f := fun (t : Fin (n + 1) → E) x => G (g⁻¹.1 *ᵥ (rat t + x))) fun t => (mG.comp (Continuous.measurable (by fun_prop))).aemeasurable]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  obtain ⟨t, ht⟩ := h y
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum t)
  rw [add_comm y] at ht
  simp only [G, Function.comp]
  rw [Set.indicator_of_mem ht, enorm_mul, ← ofReal_norm_eq_enorm (_ : Circle).1, Circle.norm_coe, ENNReal.ofReal_one, mul_one, tw_eq, tw_eq]
  simp only [dotProduct_add, coe_psi_add, psi_rat, Circle.coe_one, one_mul]

lemma detPos_deep (v : Place E) (k : ℕ) : detPos (deep v k : GA r E) = r * k * Real.log (pnorm v) := by
  rw [← neg_inj, ← log_detNorm, detNorm_apply, deep, Spectrum.det_centre, map_pow, map_pow, inorm_primeIdele]
  simp [mul_assoc]

end GeneralLinearForms.Arcs.LastRowEstimate

namespace GeneralLinearForms.Arcs
open TwistedChainBound LastRowEstimate RamanujanBound.Change RamanujanBound.Cusp MeasureTheory GaussianFoundations.Ideles Filter

theorem s_last {E : Type} [Field E] [NumberField E] (hc : St_chain E) (hd : St_dirichlet E) : St_last E := by
  intro n D a θ v ha hθ ⟨B, hB⟩ Ω hs hΩ ε hε
  obtain ⟨N, c, -⟩ := hc n D a ha
  obtain ⟨⟨C₁, h1⟩, h2⟩ := hd (n + 1) (by omega)
  obtain ⟨C₂, C2, h2⟩ := h2 v Ω hΩ
  obtain ⟨C₃, h3⟩ := local_bound hΩ hs
  have q := one_lt_pnorm' v
  have L0 := Real.log_pos q
  set L := Real.log (pnorm v) with hL
  have d0 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Nat.pos_of_ne_zero (Grand.Cusp.degree_ne_zero E)
  set d := Module.finrank ℚ E
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ ≥ (0 : ℝ), L * (n + 1) * (((n + 2) + ((n + 1) * θ * σ + B)) / (n + 2) - σ) ≤ Real.log ε - 1 := by
    have δ0 : 0 < L * (n + 1) * ((n + 2 - (n + 1) * θ) / (n + 2)) := by
      have : 0 < n + 2 - (n + 1) * θ := by linarith
      positivity
    obtain ⟨m, hm⟩ := exists_nat_ge ((L * (n + 1) * ((n + 2 + B) / (n + 2)) - (Real.log ε - 1)) / (L * (n + 1) * ((n + 2 - (n + 1) * θ) / (n + 2))))
    refine ⟨m, m.cast_nonneg, ?_⟩
    rw [div_le_iff₀ δ0] at hm
    have : L * (n + 1) * (((n + 2) + ((n + 1) * θ * m + B)) / (n + 2) - m) =
        L * (n + 1) * ((n + 2 + B) / (n + 2)) - m * (L * (n + 1) * ((n + 2 - (n + 1) * θ) / (n + 2))) := by field_simp; ring
    linarith
  obtain ⟨C₄, h4⟩ := hB σ σ0
  set s := (n + 1) * θ * σ + B
  filter_upwards [h2, eventually_ge_atTop ⌈Real.exp (1 / 2) * (C₃ * |C₄| * |C₁|) * C₂ ^ (d * ((n + 2) + s))⌉₊] with k h2 hk
  set M := C₂ * (pnorm v : ℝ) ^ ((k * (n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) + 1) * d)) with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le C2 (Real.one_le_rpow q.le (by positivity))
  have M0 : 0 < M := by linarith
  set z : GA (n + 1) E := deep v k
  have hz : detPos z = (n + 1 : ℕ) * k * L := detPos_deep v k
  have z0 : 0 ≤ detPos z := by rw [hz]; positivity
  calc _ ≤ ∫⁻ g in Ω, .ofReal (Real.exp (1 / 2)) * ∫⁻ y in arc M, ‖D.twisted a y (g * z)‖ₑ ∂volume ∂.haar := by
        refine setLIntegral_mono' hΩ.measurableSet fun g hg => (rows_le D a (N _) c _ M (h2 g hg)).trans ?_
        have := (abs_le.1 (mem_boundedDeterminantSet_iff.1 (hs hg))).1
        rw [detPos_mul, show z * g = g * z from Spectrum.commute_centre _ g]
        gcongr
        linarith
    _ ≤ .ofReal (Real.exp (1 / 2)) * ∫⁻ y in (arc M : Set (Fin (n + 1) → Adele E)), C₃ * .ofReal (|C₄| * M ^ (d * s) * Real.exp (-σ * detPos z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
          (c.comp (continuous_snd.prodMk (continuous_fst.mul_const z))).enorm.measurable.aemeasurable]
        gcongr 1
        refine setLIntegral_mono' (meas_arc M) fun y hy => (h3 _ z (c.uncurry_left y) (twisted_global D a y)).trans ?_
        gcongr
        refine (h4 M M1 y hy _ z0).trans ?_
        gcongr
        exact le_abs_self _
    _ ≤ .ofReal (Real.exp (1 / 2)) * (C₃ * .ofReal (|C₄| * M ^ (d * s) * Real.exp (-σ * detPos z)) * .ofReal (|C₁| * M ^ (d * (n + 1 + 1)))) := by
        rw [setLIntegral_const]
        gcongr
        refine (h1 M M1).trans ?_
        gcongr
        exact le_abs_self _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : M ^ (d * s) * M ^ (d * (n + 1 + 1)) * Real.exp (-σ * detPos z) =
            C₂ ^ (d * ((n + 2) + s)) * Real.exp (k * (L * (n + 1) * (((n + 2) + s) / (n + 2) - σ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add M0, show (d * s + (d * (n + 1 + 1) : ℕ) : ℝ) = d * ((n + 2) + s) by push_cast; ring,
            hM, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (pnorm_pos v), mul_assoc,
            ← Real.exp_add, hz, ← hL]
          congr 2; push_cast; field_simp; ring
        calc _ = Real.exp (1 / 2) * (C₃ * |C₄| * |C₁|) * (M ^ (d * s) * M ^ (d * (n + 1 + 1)) * Real.exp (-σ * detPos z)) := by ring
          _ ≤ Real.exp k * Real.exp (k * (Real.log ε - 1)) := by
            rw [e, ← mul_assoc]
            gcongr
            have := Nat.ceil_le.1 hk
            have := Real.add_one_le_exp k
            linarith
          _ = _ := by rw [← Real.exp_add, show k + k * (Real.log ε - 1) = k * Real.log ε by ring, Real.exp_nat_mul, Real.exp_log hε]

end GeneralLinearForms.Arcs
