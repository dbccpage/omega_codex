import Gln.GaussianModel.AllRanks.Chain.Blocks.Bounded

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Matrix
open scoped CompactlySupported

variable {ι : Type} [Fintype ι] {μ ν : Measure (ι → 𝔸)} {U : Set (ι → 𝔸)} {f : (ι → 𝔸) → ℝ} {φ : Test ι ℝ}

def corr (f : (ι → 𝔸) → ℝ) (u : ι → 𝔸) : ℝ := ∫ v, f (u + v) * f v

def PosDef (μ : Measure (ι → 𝔸)) : Prop := ∀ f, Continuous f → HasCompactSupport f → 0 ≤ ∫ u, corr f u ∂μ

theorem continuous_autocorrelation (c : Continuous f) (k : HasCompactSupport f) : Continuous (corr f) := by
  obtain ⟨C, b⟩ := c.bounded_above_of_compact_support k
  exact continuous_of_dominated (bound := fun v => C * ‖f v‖) (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun u => .of_forall fun v => by grw [norm_mul, b]) ((c.integrable_of_hasCompactSupport k).norm.const_mul C) (.of_forall (by fun_prop))

theorem hasCompactSupport_autocorrelation (k : HasCompactSupport f) : HasCompactSupport (corr f) := by
  refine .of_support_subset_isCompact (k.isCompact.add k.isCompact.neg) fun u m => ?_
  obtain ⟨v, z⟩ := exists_ne_zero_of_integral_ne_zero m
  exact ⟨u + v, subset_tsupport _ (left_ne_zero_of_mul z), -v, neg_mem_neg.2 (subset_tsupport _ (right_ne_zero_of_mul z)), by simp⟩

theorem abs_re_psi (a : 𝔸) : ‖(psi a : ℂ).re‖ ≤ 1 := (Complex.abs_re_le_norm _).trans (by simp)

theorem integral_cos_mul [SFinite μ] {g : (ι → 𝔸) → ℝ} (j : Integrable g) (i : Integrable f μ) :
    ∫ x, (∫ ξ, (psi (x ⬝ᵥ ξ) : ℂ).re * g ξ) * f x ∂μ = ∫ ξ, g ξ * ∫ x, (psi (x ⬝ᵥ ξ) : ℂ).re * f x ∂μ := by
  simp only [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr with ξ; congr with x; ring
  refine ((i.mul_prod j).bdd_mul (f := fun z => (psi (z.1 ⬝ᵥ z.2) : ℂ).re) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun _ => abs_re_psi _)).congr (.of_forall fun z => ?_)
  simp only [Function.uncurry]; ring

theorem integral_mirror_mul [SFinite μ] (φ : Test ι ℝ) (i : Integrable f μ) :
    ∫ x, Test.mirror φ x * f x ∂μ = ∫ ξ, φ ξ * ∫ x, (psi (x ⬝ᵥ ξ) : ℂ).re * f x ∂μ := by
  simp only [mirror_eq_integral, integral_cos_mul φ.integrable i]

theorem PosDef.mirror_mul [IsFiniteMeasureOnCompacts μ] (h : PosDef μ) (p : ∀ x, 0 ≤ φ x) (c : Continuous f) (k : HasCompactSupport f) :
    0 ≤ ∫ x, Test.mirror φ x * corr f x ∂μ := by
  have i {f} (c : Continuous f) (k : HasCompactSupport f) : Integrable (corr f) μ := (continuous_autocorrelation c k).integrable_of_hasCompactSupport (hasCompactSupport_autocorrelation k)
  rw [integral_mirror_mul φ (i c k)]
  refine integral_nonneg fun ξ => mul_nonneg (p ξ) ?_
  have a : Continuous fun x => (psi (x ⬝ᵥ ξ) : ℂ).re * f x := by fun_prop
  have b : Continuous fun x => (psi (x ⬝ᵥ ξ) : ℂ).im * f x := by fun_prop
  refine (add_nonneg (h _ a k.mul_left) (h _ b k.mul_left)).trans_eq ?_
  rw [← integral_add (i a k.mul_left) (i b k.mul_left)]
  congr with x
  rw [corr, corr, corr, ← integral_const_mul, ← integral_add]
  · congr with v
    have := Circle.normSq_coe (psi (v ⬝ᵥ ξ))
    simp only [add_dotProduct, coe_psi_add, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at this ⊢
    linear_combination (psi (x ⬝ᵥ ξ) : ℂ).re * f (x + v) * f v * this
  all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) k.mul_left.mul_left

theorem exists_small_ideles : ∃ a : ℕ → 𝔸ˣ, Tendsto (fun k => (a k).1) atTop (𝓝 0) := by
  have (k : ℕ) : IsUnit ((1 / (k + 1), algebraMap ℚ 𝔸f k.factorial) : 𝔸) :=
    Prod.isUnit_iff.2 ⟨.mk0 _ (by positivity), .map _ (.mk0 _ (by positivity))⟩
  refine ⟨fun k => (this k).unit, tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds (hasBasis_multiples.tendsto_right_iff.2 fun N z => ?_)⟩
  exact (eventually_ge_atTop N).mono fun k l => multiples_le_of_dvd (Nat.dvd_factorial (by omega) l) (algebraMap_mem_multiples.2 ⟨1, by simp⟩)

theorem PosDef.mirror (h : PosDef μ) (i : Integrates μ) (p : ∀ x, 0 ≤ φ x) : 0 ≤ ∫ x, Test.mirror φ x ∂μ := by
  classical
  have := i.finite
  obtain ⟨β, b⟩ := exists_bump_at (u := (0 : ι → 𝔸)) univ_mem
  obtain ⟨a, t⟩ := exists_small_ideles
  have c := continuous_autocorrelation β.continuous b.compact
  obtain ⟨C, l⟩ := c.bounded_above_of_compact_support (hasCompactSupport_autocorrelation b.compact)
  have pos : 0 < corr β 0 := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) b.compact.mul_left
    (fun _ => mul_nonneg (b.1 _) (b.1 _)) (by simp [b.3 rfl])
  refine nonneg_of_mul_nonneg_left ?_ pos
  rw [← integral_mul_const]
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence (F := fun k x => Test.mirror φ x * corr β ((a k).1 • x)) _
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) ((i (Test.mirror φ)).norm.mul_const C) (fun k => .of_forall fun x => by grw [norm_mul, l])
    (.of_forall fun x => ((c.tendsto 0).comp (by simpa using t.smul_const x)).const_mul _)) fun k => ?_
  let g : GL ι 𝔸 := Units.map (scalar ι).toMonoidHom (a k)
  have e (x) : g.1 *ᵥ x = (a k).1 • x := by funext i; simp [g]
  have key (x) : corr (fun v => β (g.1 *ᵥ v)) x = (absDet g)⁻¹ * corr β ((a k).1 • x) := by
    simp only [corr, mulVec_add, ← e]; exact integral_mulVec g fun v => β (g.1 *ᵥ x + v) * β v
  have := h.mirror_mul (f := fun v => β (g.1 *ᵥ v)) p (β.continuous.comp (continuous_mulVec _))
    (by simp only [e]; exact b.compact.comp_homeomorph (Homeomorph.smul (a k)))
  simp only [key, mul_left_comm _ (absDet g)⁻¹, integral_const_mul] at this
  exact nonneg_of_mul_nonneg_right this (inv_pos.2 (absDet_pos g))

theorem exists_measure (L : Test ι ℝ →ₗ[ℝ] ℝ) (p : ∀ φ : Test ι ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ L φ) :
    ∃ ν : Measure (ι → 𝔸), IsFiniteMeasureOnCompacts ν ∧ ∀ φ : Test ι ℝ, HasCompactSupport φ → ∫ x, φ x ∂ν = L φ := by
  let s : PointedCone ℝ (Test ι ℝ × C_c(ι → 𝔸, ℝ)) :=
    { carrier := {z | ∀ x, 0 ≤ z.1 x + z.2 x}
      zero_mem' := by simp
      add_mem' a b x := (add_nonneg (a x) (b x)).trans_eq (add_add_add_comm ..)
      smul_mem' c z a x := (mul_nonneg c.2 (a x)).trans_eq (mul_add ..) }
  obtain ⟨g, e, q⟩ := riesz_extension s ((L ∘ₗ .fst ℝ _ _).toPMap (LinearMap.snd ℝ _ _).ker)
    (fun ⟨z, (e : z.2 = 0)⟩ m => p _ fun x => by simpa [e] using m x) fun ⟨φ, f⟩ => by
      obtain ⟨β, b⟩ := exists_bump f.hasCompactSupport isOpen_univ (subset_univ _)
      obtain ⟨C, l⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
      refine ⟨⟨(C • β - φ, 0), rfl⟩, fun x => ?_⟩
      suffices 0 ≤ C * β x + f x by simpa
      by_cases m : x ∈ tsupport f
      · have : -C ≤ f x := (abs_le.1 (l x)).1
        rw [b.3 m]; linarith
      · simpa [image_eq_zero_of_notMem_tsupport m] using mul_nonneg ((norm_nonneg _).trans (l x)) (b.1 x)
  refine ⟨RealRMK.rieszMeasure (.mk₀ (g ∘ₗ .inr ℝ _ _) fun f a => q _ fun x => by simpa using a x), inferInstance, fun φ k => ?_⟩
  let f : C_c(ι → 𝔸, ℝ) := ⟨⟨φ, φ.continuous⟩, k⟩
  have a := q ((φ, 0) - (0, f)) fun x => by simp [f]
  have b := q ((0, f) - (φ, 0)) fun x => by simp [f]
  rw [map_sub, sub_nonneg] at a b
  exact (RealRMK.integral_rieszMeasure _ f).trans ((a.antisymm b).trans (e ⟨(φ, 0), rfl⟩))

def integralOf (i : Integrates μ) : Test ι ℝ →ₗ[ℝ] ℝ := ⟨⟨fun φ => ∫ x, φ x ∂μ, fun φ ψ => integral_add (i φ) (i ψ)⟩, fun a _ => integral_smul a _⟩

theorem integral_translate_add (i : Integrates μ) (φ : Test ι ℝ) (u) :
    ∫ x, Test.mirror (Test.translate u φ) x ∂μ + ∫ x, Test.mirror (Test.translate (-u) φ) x ∂μ = 2 * ∫ x, (psi (x ⬝ᵥ u) : ℂ).re * Test.mirror φ x ∂μ := by
  rw [← integral_add (i _) (i _), ← integral_const_mul]; simp only [mirror_translate_add, mul_assoc]

theorem bounded_of_eq [IsFiniteMeasureOnCompacts ν] (i : Integrates μ) (e : ∀ φ : Test ι ℝ, HasCompactSupport φ → ∫ x, φ x ∂ν = ∫ x, Test.mirror φ x ∂μ) :
    Bounded ν := by
  obtain ⟨K, k, β, a⟩ := exists_bump_nhds (u := (0 : ι → 𝔸)) univ_mem
  have c (u) : HasCompactSupport (Test.translate u β) := a.compact.comp_homeomorph (Homeomorph.subRight u)
  refine .of_nhds (C := 2 * ∫ x, ‖Test.mirror β x‖ ∂μ) k fun u => ?_
  refine (((Test.continuous _).integrable_of_hasCompactSupport (c (-u))).measure_le_integral (.of_forall fun _ => a.1 _)
    fun x m => (a.3 (by simpa [add_comm] using m)).ge).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (le_add_of_nonneg_left (integral_nonneg (μ := ν) (f := Test.translate u β) fun _ => a.1 _)).trans ?_
  rw [e _ (c _), e _ (c _), integral_translate_add i β u]
  gcongr 2 * ?_
  exact (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (i _).norm (.of_forall fun x => by grw [norm_mul, abs_re_psi, one_mul]))

theorem _root_.Grand.Chain.IsTransform.bounded (h : IsTransform μ ν) : Bounded μ := have := h.left.finite; bounded_of_eq h.right fun φ _ => (h.eq' φ).symm

theorem PosDef.exists_transform [μ.IsNegInvariant] (h : PosDef μ) (b : Bounded μ) : ∃ ν, IsTransform μ ν := by
  have i := b.integrates
  let L := integralOf i ∘ₗ Test.mirror
  obtain ⟨ν, _, e⟩ := exists_measure L fun φ => h.mirror i
  have b' := bounded_of_eq i e
  have eq (φ : Test ι ℝ) : L φ = integralOf b'.integrates φ := by
    have z := φ.level_pos
    obtain ⟨k, A, a, hA⟩ := b.abs_integral_le z.ne'
    obtain ⟨k', B, c, hB⟩ := b'.abs_integral_le z.ne'
    obtain ⟨l, C, d, hC⟩ := Test.sobolev_le ι k
    refine eq_of_forall_dist_le fun ε p => ?_
    obtain ⟨ψ, s, dv, near⟩ := exists_compact_near φ (max l k') (ε := ε / (A * C * φ.level ^ l + B)) (by positivity)
    have : (Test.mirror (φ - ψ)).seminorm k ≤ C * (φ.level ^ l * (φ - ψ).seminorm (max l k')) := by
      grw [← Test.gauge_le dv z.ne' (Test.seminorm_mono _ le_sup_left), ← hC]
      exact le_max_of_le_right (le_mul_of_one_le_left (Test.seminorm_nonneg ..) (one_le_pow₀ (mod_cast Test.level_pos _)))
    have x : |L (φ - ψ)| ≤ _ := hA (Test.mirror (φ - ψ)) ((Test.level_mirror_dvd _).trans dv)
    have y : |integralOf b'.integrates (φ - ψ)| ≤ _ := hB _ dv
    grw [this, map_sub, ← e ψ s] at x
    grw [Test.seminorm_mono _ (le_max_right l k'), map_sub] at y
    rw [le_div_iff₀' (by positivity)] at near
    exact (dist_triangle_right _ _ (∫ x, ψ x ∂ν)).trans ((add_le_add x y).trans (by linarith))
  refine ⟨ν, i, b'.integrates, eq, fun φ => (eq _).symm.trans ?_⟩
  change ∫ x, Test.mirror (Test.mirror φ) x ∂μ = _
  simp only [Test.mirror_mirror]
  rw [integral_div, integral_add (i φ) (i φ).comp_neg, integral_neg_eq_self]; ring

theorem exists_le_transform (o : U ∈ 𝓝 0) : ∃ V ∈ 𝓝 0, ∃ C, ∀ μ ν, IsTransform μ ν → μ V ≤ .ofReal C * ν U := by
  obtain ⟨W, w, half⟩ := exists_nhds_zero_half o
  obtain ⟨β, b⟩ := exists_bump_at (inter_mem w (neg_mem_nhds_zero _ w))
  have mem {x} (z : β x ≠ 0) : x ∈ W ∧ -x ∈ W := not_not.1 (mt b.4 z)
  have p : 0 < Test.mirror β 0 := Test.mirror_apply_zero β ▸
    β.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) b.compact b.1 (by simp [b.3 rfl])
  obtain ⟨c, c0, l⟩ := exists_between (mul_pos p p)
  refine ⟨{x | c < Test.mirror β x * Test.mirror β x}, (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds l, Test.mirror β 0 / c, fun μ ν h => ?_⟩
  by_cases t : ν U = ⊤
  · rw [t, ENNReal.mul_top (by positivity)]; exact le_top
  have := h.left.finite
  have i : Integrable (fun x => Test.mirror β x * Test.mirror β x) μ := h.left ((Test.mirror β).mul (Test.mirror β))
  have key {u} (m : u ∈ W) : ∫ x, Test.mirror (Test.translate u β) x ∂μ ≤ (ν U).toReal := by
    rw [h.eq, ← ENNReal.ofReal_le_iff_le_toReal t]
    exact integral_le_measure (fun _ _ => b.2 _) fun x n => (b.4 (x := x - u) fun z => n (by simpa using half _ z.1 u m)).le
  refine ((i.div_const c).measure_le_integral (.of_forall fun _ => div_nonneg (mul_self_nonneg _) c0.le) fun x m => (one_le_div c0).2 (le_of_lt m)).trans ?_
  rw [← ENNReal.ofReal_toReal t, ← ENNReal.ofReal_mul (by positivity), integral_div, div_mul_eq_mul_div, integral_mirror_mul β (h.left _),
    Test.mirror_apply_zero, ← integral_mul_const]
  gcongr ENNReal.ofReal (?_ / _)
  refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (β.integrable.mul_const _) (.of_forall fun u => ?_))
  by_cases z : β u = 0
  · simp [z]
  have pos (u) : 0 ≤ ∫ x, Test.mirror (Test.translate u β) x ∂μ := h.eq _ ▸ integral_nonneg fun _ => b.1 _
  rw [norm_mul, Real.norm_of_nonneg (b.1 u)]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (b.1 u) <;> linarith [integral_translate_add h.left β u, key (mem z).1, key (mem z).2, pos u, pos (-u)]

end Grand.Chain.Blocks
