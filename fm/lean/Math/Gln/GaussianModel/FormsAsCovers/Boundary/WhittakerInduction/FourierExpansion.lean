import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.DistributionValuedMeasure
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Test Grand.𝔸 Filter Topology Set MeasureTheory
open Matrix hiding vec map
variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {S : Set X} {N : ℕ}

theorem graph_inverse (A : Matrix ι ι 𝔸) (x) : fromCols (1 : Matrix ι ι 𝔸) (0 : Matrix ι ι 𝔸) *ᵥ fromRows 1 A *ᵥ x = x := by
  rw [fromRows_mulVec, fromCols_mulVec_sumElim]; simp

def along (φ h : Test ι ℂ) (A : Matrix ι ι 𝔸) : Test ι ℂ :=
  Test.comp (fromRows 1 A).mulVecLin ⟨(fromCols 1 0).mulVecLin, graph_inverse A⟩ (φ.tensor h)

@[simp] theorem along_apply (φ h : Test ι ℂ) (A x) : along φ h A x = φ x * h (A *ᵥ x) := by simp [along]

variable {M : X → Matrix ι ι 𝔸}

theorem along_le (m : Continuous M) (c : IsCompact S) (z : N ≠ 0) : ∃ D ≠ 0, ∀ k, ∃ C ≥ 0, ∀ φ h : Test ι ℂ, φ.level ∣ N → h.level ∣ N → ∀ a ∈ S,
    (along φ h (M a)).level ∣ D ∧ (along φ h (M a)).seminorm k ≤ C * (φ.seminorm k * h.seminorm k) := by
  obtain ⟨D, d, A, p, b⟩ := LevelSeminormBound.family c (P := fun a => fromRows 1 (M a))
    (continuous_matrix <| Sum.rec (fun _ _ => continuous_const) fun i j => m.matrix_elem i j) continuous_const fun a => graph_inverse (M a)
  refine ⟨D * N, mul_ne_zero d z, fun k => ⟨A ^ k * 2 ^ k, by positivity, fun φ h u v a s => ⟨?_, ?_⟩⟩⟩
  · exact ((b a s).dvd (φ := φ.tensor h) fun _ => rfl).trans (mul_dvd_mul_left _ (level_tensor_dvd u v))
  · grw [(b a s).le (φ := φ.tensor h) (ψ := along φ h (M a)) (fun _ => rfl) k, seminorm_tensor_le]; apply le_of_eq; ring

theorem isFamily_along (m : Continuous M) (φ h : Test ι ℂ) : IsFamily fun a => along φ h (M a) where
  continuous y := by simp only [along_apply]; fun_prop
  steady c :=
    have ⟨D, z, b⟩ := along_le m c (mul_ne_zero φ.level_ne_zero h.level_ne_zero)
    have b k := (b k).choose_spec.2 φ h (dvd_mul_right ..) (dvd_mul_left ..)
    ⟨D, z, fun a s => (b 0 a s).1, fun k => ⟨_, fun a s => (b k a s).2⟩⟩

abbrev rePart : Test ι ℂ →ₗ[ℝ] Test ι ℝ := Test.map Complex.reCLM

omit [DecidableEq ι] in
theorem seminorm_rePart (φ : Test ι ℂ) (k) : (rePart φ).seminorm k ≤ φ.seminorm k := by simpa using seminorm_map_le Complex.reCLM φ k

omit [DecidableEq ι] in
theorem IsFamily.re {Φ : X → Test ι ℂ} (h : IsFamily Φ) : IsFamily fun a => rePart (Φ a) where
  continuous y := Complex.continuous_re.comp (h.continuous y)
  steady c := (h.steady c).imp fun _ s => ⟨s.1, s.2.mono fun _ => (level_map_dvd ..).trans,
    fun k => (s.3 k).imp fun _ b => b.mono fun _ => (seminorm_rePart ..).trans⟩

omit [DecidableEq ι] in
theorem eq_zero_of_compact {T : Test ι ℂ → ℝ} (sub : ∀ φ ψ, T (φ - ψ) = T φ - T ψ) (z : ∀ φ : Test ι ℂ, HasCompactSupport φ → T φ = 0)
    (φ : Test ι ℂ) (b : BoundedAt T φ.level) : T φ = 0 := by
  obtain ⟨k, C, b⟩ := b
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := atTop) (f := fun R : ℝ => C * (φ - cutoff R φ).seminorm k)
    (by simpa using (tendsto_cutoff φ 0 k).const_mul C) ((eventually_gt_atTop 0).mono fun R p => ?_))
  have := b (φ - cutoff R φ) (level_sub_dvd dvd_rfl (level_cutoff_dvd ..))
  rwa [sub, z (cutoff R φ), sub_zero] at this
  refine .intro ((split ι).symm.isCompact_preimage.2 ((isCompact_closedBall 0 R).prod (isCompact_lattice (q := ((cutoff R φ).level : ℚ)⁻¹)))) fun x m => ?_
  by_contra n
  exact m ⟨mem_closedBall_zero_iff.2 (of_cutoff p n), (cutoff R φ).hasLevel.support n⟩

omit [DecidableEq ι] in
theorem integral_periodic {F : (ι → 𝔸) → ℝ} (per : ∀ t x, F (rat t + x) = F x) {μ : Test ι ℂ} (i : Integrable fun x => F x • μ x)
    (z : ∀ t, transform μ (rat t) = 0) : ∫ x, F x • μ x = 0 := by
  have d := isAddFundamentalDomain (measurableSet_tile (ι := ι)) existsUnique_mem_tile
  rw [d.integral_eq_tsum'' _ i, ← integral_tsum]
  · refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    refine ((Equiv.ofInjective _ (rat_injective (ι := ι))).tsum_eq _).symm.trans ?_
    change ∑' t, F (rat t + x) • μ (rat t + x) = 0
    simp only [per, tsum_const_smul'', ← poisson_shift, z, smul_zero, tsum_zero]
  · exact fun g => (i.comp_add_left g.1).1.restrict
  · rw [← d.lintegral_eq_tsum'' fun x => ‖F x • μ x‖ₑ]; exact i.2.ne

def smear (g μ : Test ι ℂ) (A : Matrix ι ι 𝔸) : Test ι ℂ := reflect (transform (along (transform g) (reflect (transform μ)) Aᵀ))

theorem transform_smear (g μ : Test ι ℂ) (A) : transform (smear g μ A) = along (transform g) (reflect (transform μ)) Aᵀ :=
  transform_reflect_transform _

theorem smear_apply (g μ : Test ι ℂ) (A y) : smear g μ A y = ∫ x, g (y + A *ᵥ x) * μ x := by
  simp only [← inversion g, ← integral_mul_const]
  rw [integral_integral_swap, smear, reflect_apply, transform_apply]
  · congr with ξ
    rw [along_apply, reflect_apply, transform_apply μ, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    congr with x
    simp only [neg_dotProduct, neg_neg, smul_eq_mul, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, mulVec_transpose, ← dotProduct_mulVec,
      dotProduct_comm ξ]
    ring
  · refine (μ.integrable.norm.mul_prod (transform g).integrable.norm).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => by simp [Function.uncurry, mul_comm])
    unfold Function.uncurry; fun_prop

variable [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X] {K : Pairing X ι}

variable (S K M) in
def form (φ h : Test ι ℂ) : ℝ := value S K fun a => rePart (along φ h (M a))

namespace IsPairing
variable (p : IsPairing S K) (c : IsCompact S) (m : Continuous M)
include p c m

theorem tendsto_form (φ h) : Tendsto (riemann K fun a => rePart (along φ h (M a))) (parts S) (𝓝 (form S M K φ h)) :=
  p.tendsto c (isFamily_along m φ h).re

theorem form_sub {φ φ' φ'' h h' h'' : Test ι ℂ} (e : ∀ x y, φ x * h y = φ' x * h' y - φ'' x * h'' y) :
    form S M K φ h = form S M K φ' h' - form S M K φ'' h'' := by
  have := parts_neBot c
  have e (A) : along φ h A = along φ' h' A - along φ'' h'' A := by ext; simp [e]
  exact tendsto_nhds_unique (p.tendsto_form c m ..) (((p.tendsto_form c m ..).sub (p.tendsto_form c m ..)).congr (by simp [riemann, e]))

theorem form_le (z : N ≠ 0) : ∃ k, ∃ C ≥ 0, ∀ φ h : Test ι ℂ, φ.level ∣ N → h.level ∣ N → |form S M K φ h| ≤ C * (φ.seminorm k * h.seminorm k) := by
  have := parts_neBot c
  obtain ⟨D, d, b⟩ := along_le m c z
  obtain ⟨k, C, q, r⟩ := p.riemann_le c d
  obtain ⟨A, a, b⟩ := b k
  refine ⟨k, C * A, by positivity, fun φ h u v => le_of_tendsto' (p.tendsto_form c m φ h).abs fun π => ?_⟩
  rw [mul_assoc]
  exact r _ _ (mul_nonneg a (mul_nonneg (seminorm_nonneg ..) (seminorm_nonneg ..)))
    (fun x s => ⟨(level_map_dvd ..).trans (b φ h u v x s).1, (seminorm_rePart ..).trans (b φ h u v x s).2⟩) π

theorem form_eq_zero {h} (z : ∀ φ : Test ι ℂ, HasCompactSupport φ → form S M K φ h = 0) (φ) : form S M K φ h = 0 :=
  have ⟨k, C, _, b⟩ := p.form_le c m (mul_ne_zero φ.level_ne_zero h.level_ne_zero)
  eq_zero_of_compact (T := (form S M K · h)) (fun _ _ => p.form_sub c m (by simp [sub_mul])) z φ
    ⟨k, C * h.seminorm k, fun ψ d => (b ψ h (d.mul_right _) (dvd_mul_left ..)).trans_eq (by ring)⟩

theorem form_congr {φ} {F : (ι → 𝔸) → ℝ} (f : Continuous F) (per : ∀ t x, F (rat t + x) = F x)
    (e : ∀ μ : Test ι ℂ, HasCompactSupport μ → form S M K φ (reflect (transform μ)) = ∫ x, F x * (μ x).re)
    {h h' : Test ι ℂ} (eq : ∀ t, h (rat t) = h' (rat t)) : form S M K φ h = form S M K φ h' := by
  obtain ⟨B, b⟩ := (isCompact_univ_pi fun _ : ι => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_Zhat).exists_bound_of_continuousOn f.continuousOn
  have b (x) : ‖F x‖ ≤ B := have ⟨t, s, _⟩ := existsUnique_mem_tile x; per t x ▸ b _ fun i u => ⟨Ico_subset_Icc_self (s i u).1, (s i u).2⟩
  have pb := (norm_nonneg _).trans (b 0)
  have i (μ : Test ι ℂ) : Integrable fun x => F x • μ x := μ.integrable.bdd_smul B f.aestronglyMeasurable (.of_forall b)
  have (μ : Test ι ℂ) : form S M K φ (reflect (transform μ)) - (∫ x, F x • μ x).re = 0 := by
    refine eq_zero_of_compact (T := fun μ => form S M K φ (reflect (transform μ)) - (∫ x, F x • μ x).re) (fun μ ν => ?_) (fun μ s => ?_) μ ?_
    · simp only [Test.sub_apply, smul_sub]
      rw [integral_sub (i μ) (i ν), Complex.sub_re, p.form_sub c m (φ' := φ) (φ'' := φ) (h' := reflect (transform μ)) (h'' := reflect (transform ν))]
      exacts [by ring, by simp [mul_sub]]
    · rw [e μ s, sub_eq_zero]; simpa using integral_re (i μ)
    obtain ⟨k, C, q, le⟩ := p.form_le c m (mul_ne_zero φ.level_ne_zero μ.level_ne_zero)
    obtain ⟨l, A, pa, a⟩ := seminorm_transform_le ι ℂ k
    obtain ⟨D, pd, d⟩ := integral_norm_le ι ℂ
    have := φ.seminorm_nonneg k
    refine ⟨l + (Fintype.card ι + 1), (C * φ.seminorm k * A + B * D) * μ.level ^ Fintype.card ι, fun ν dv => ?_⟩
    have g {j} (s : j ≤ l + (Fintype.card ι + 1)) : ν.level ^ Fintype.card ι * ν.seminorm j ≤ μ.level ^ Fintype.card ι * ν.seminorm (l + (Fintype.card ι + 1)) := by
      have := ν.seminorm_nonneg j
      gcongr; exacts [Nat.le_of_dvd μ.level_pos dv, ν.seminorm_mono s]
    have s : ‖∫ x, F x • ν x‖ ≤ B * ∫ x, ‖ν x‖ := integral_const_mul B _ ▸
      norm_integral_le_of_norm_le (ν.integrable.norm.const_mul B) (.of_forall fun x => by grw [norm_smul, b])
    grw [norm_sub_le, Real.norm_eq_abs, Real.norm_eq_abs, Complex.abs_re_le_norm, s, d, le φ _ (dvd_mul_right ..)
      ((level_reflect_dvd _).trans ((level_transform_dvd _).trans (dv.mul_left _))), seminorm_reflect_le, a, g (j := l) (by omega), g (j := Fintype.card ι + 1) (by omega)]
    apply le_of_eq; ring
  have k : reflect (transform (transform (h - h'))) = h - h' := by ext x; rw [reflect_apply, transform_transform, neg_neg]
  have := this (transform (h - h'))
  rwa [k, integral_periodic per (i _) fun t => by rw [transform_transform, ← map_neg, Test.sub_apply, eq, sub_self], Complex.zero_re, sub_zero,
    p.form_sub c m (φ' := φ) (φ'' := φ) (h' := h) (h'' := h') (by simp [mul_sub]), sub_eq_zero] at this

end IsPairing
end FormsAsCovers.Boundary
