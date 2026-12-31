import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.UnipotentSmoothing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
variable {E : Type} [Field E] [NumberField E] {n A : ℕ} {r ε : ℝ} {F W : GA n E → ℝ}

structure _root_.FormsAsCovers.Boundary.SumsTo (r : ℝ) (A : ℕ) (F : GA n E → ℝ) (ε : ℝ) (W : GA n E → ℝ) : Prop where
  continuous : Continuous W
  compact : HasCompactSupport W
  det {g} : W g ≠ 0 → |detPos g| ≤ r
  le (g) : height g ^ A * |F g - ∑' γ, W (global γ * g)| ≤ ε

theorem per_top (W : GA n E → ℝ) (g) : ∑' γ, W (global γ * g) = per n W g :=
  (tsum_subtype_eq_of_support_subset (s := (pinned n E n : Set (GL (Fin n) E))) fun _ _ _ _ => by omega).symm

theorem per_top_global (W : GA n E → ℝ) (γ g) : per n W (global γ * g) = per n W g := per_global (fun _ _ => by omega) g

theorem detPos_global_mul (γ) (g : GA n E) : detPos (global γ * g) = detPos g := by rw [detPos_mul, detPos_global, zero_add]

theorem _root_.FormsAsCovers.Boundary.exists_sumsTo (c : Continuous F) (left : ∀ γ g, F (global γ * g) = F g) (det : ∀ g, F g ≠ 0 → |detPos g| ≤ r) {B}
    (b : ∀ g, height g ^ (A + 1) * |F g| ≤ B) (p : 0 < ε) : ∃ W, SumsTo r A F ε W := by
  obtain ⟨C, k, low⟩ := mahler E n r (B / ε)
  obtain ⟨β, one, -, cb, m⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (Set.disjoint_empty _)
  refine ⟨fun g => F g / max (per n β g) 1 * β g, (c.div ((continuous_per β.2 cb).max continuous_const) fun _ => by positivity).mul β.2, cb.mul_left,
    fun h => det _ fun z => h (by simp [z]), fun g => ?_⟩
  simp only [left, per_top_global]
  rw [tsum_mul_left, per_top]
  by_cases z : F g = 0
  · simp [z, p.le]
  have hp := height_pos g
  obtain l | l := le_or_gt 1 (per n β g)
  · rw [max_eq_left l, div_mul_cancel₀ _ (by positivity)]; simp [p.le]
  have pos : 0 ≤ per n β g := tsum_nonneg fun _ => (m _).1
  have high : B / ε ≤ height g := le_of_not_ge fun h => l.not_ge <| by
    obtain ⟨γ, x, mx, rfl⟩ := low g (det g z) h
    simpa [one mx, per_top] using (summable_global cb (global γ * x)).le_tsum γ⁻¹ fun _ _ => (m _).1
  rw [max_eq_right l.le, div_one, ← mul_one_sub, abs_mul, ← le_div_iff₀' (by positivity)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by grind)).trans (((le_div_iff₀' (by positivity)).2 (b g)).trans (div_pow_le p hp high A))

theorem IsPartition.continuous_smoothed {b : Adele E → ℝ} (h : IsPartition b) {w : GA n E → ℂ} (c : Continuous w) (a) : Continuous (smoothed b a w) :=
  continuousOn_univ.1 <| continuousOn_integral_of_compact_support (isCompact_univ_pi fun _ => h.2)
    ((Complex.continuous_ofReal.comp' (continuous_finsetProd _ fun p _ => h.1.comp' (continuous_apply p))).snd'.fun_mul
      ((c.comp' (continuous_upper.snd'.fun_mul continuous_fst)).fun_mul (continuous_additiveCharacter₆.comp' continuous_simple.fun_neg).snd')).continuousOn
    fun g y _ o => mul_eq_zero_of_left (by_contra fun ne => o fun p _ =>
      subset_tsupport _ (Finset.prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 ne) p (Finset.mem_univ p))) _

theorem _root_.FormsAsCovers.Boundary.SumsTo.exists_error [NeZero n] {f : GA n E → ℂ} (h : SumsTo r A (fun g => (f g).re) ε W) (p : 0 < ε) (c : IsCusp f) (d : Decays f)
    (det : ∀ g, f g ≠ 0 → |detPos g| ≤ r) {b} (part : IsPartition b) {a : E} (ne : a ≠ 0) {t : Fin n → Adele E} (nz : t ≠ 0) {O} (o : O ∈ 𝓝 (Pi.single 0 1)) :
    ∃ w V, IsWhittaker a w ∧ (∀ g ∈ tsupport w, g.1 *ᵥ t ∈ O) ∧ SumsTo (r + 1) A 0 1 V ∧
      ∀ g : GA n E, g.1 *ᵥ t ∈ Set.range rat → W g = (smoothed b a w g).re + 2 * ε * V g := by
  obtain ⟨w, i, s, near⟩ := exists_whittaker c d ne nz o (r + 1) A p
  let χ (g : GA n E) := max 0 (min 1 (r + 1 - |detPos g|))
  have inv (y g) : χ (upper y * g) = χ g := by
    have : detPos (RamanujanBound.Change.upper y) = 0 := by simpa using log_detNorm (upper y)
    simp only [χ, detPos_mul, this, zero_add]
  replace i := i.mul (θ := fun g => χ g) (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min (continuous_const.sub continuous_detPos.abs))))
    fun y g => by rw [inv]
  generalize e : (fun g => (χ g : ℂ)) * w = w' at i
  let D (g) := W g - (smoothed b a w' g).re
  have cD : Continuous D := h.1.sub (Complex.continuous_re.comp (part.continuous_smoothed i.1 a))
  have k := part.compact_smoothed (a := a) i.2
  have kD : HasCompactSupport D := h.2.sub (k.comp_left Complex.zero_re)
  let m (g) := max (2 * ε) (height g ^ A * |per n D g|)
  have pos (g) : 0 < m g := by positivity
  refine ⟨w', fun g => (m g)⁻¹ * D g, i, fun g h => s g (tsupport_mul_subset_right (e ▸ h)),
    ⟨((continuous_const.max ((continuous_height.pow A).mul (continuous_per cD kD).abs)).inv₀ fun g => (pos g).ne').mul cD, kD.mul_left,
      fun {g} ne => by_contra fun l => right_ne_zero_of_mul ne ?_, fun g => ?_⟩, fun g q => ?_⟩
  · simp [D, show W g = 0 by have := h.det (g := g); grind, smoothed, ← e, inv, show χ g = 0 by grind]
  · simp only [m, height_global_mul, per_top_global]
    rw [tsum_mul_left, per_top, Pi.zero_apply, zero_sub, abs_neg, abs_mul, mul_left_comm, abs_inv, abs_of_pos (pos g)]
    exact inv_mul_le_one_of_le₀ (le_max_right ..) (pos g).le
  suffices m g = 2 * ε by simp only [this, D]; field_simp; ring
  have sum : per n D g = ∑' γ, W (global γ * g) - (χ g * ∑' γ, w (global γ * g)).re := by
    rw [← per_top]
    refine ((summable_global h.2 g).tsum_sub (summable_global (k.comp_left Complex.zero_re) g)).trans ?_
    refine congrArg _ ((Complex.re_tsum (summable_global k g)).symm.trans ?_)
    rw [tsum_global_congr k i.2 (part.sum_smoothed i), ← e]
    simp only [Pi.mul_apply, χ, detPos_global_mul, tsum_mul_left]
  have hp := height_pos g
  have same : χ g * f g = f g := (eq_or_ne (f g) 0).elim (by simp +contextual) fun h => by simp [show χ g = 1 by have := det g h; grind]
  have : height g ^ A * |(f g - χ g * ∑' γ, w (global γ * g)).re| ≤ ε := by
    grw [Complex.abs_re_le_norm, ← same, ← mul_sub, norm_mul]
    obtain l | l := le_total |detPos g| (r + 1)
    · grw [show ‖(χ g : ℂ)‖ ≤ 1 by rw [Complex.norm_real, Real.norm_eq_abs]; grind, one_mul, near g q l]
    · simp [show χ g = 0 by grind, p.le]
  refine max_eq_left ?_
  grw [sum, abs_sub_le _ (f g).re, mul_add, abs_sub_comm, h.le, ← Complex.sub_re, this, two_mul]

end FormsAsCovers.Boundary.Whittaker
