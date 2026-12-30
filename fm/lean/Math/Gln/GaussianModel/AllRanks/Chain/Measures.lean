import Gln.GaussianModel.AllRanks.TestFunctions.Defs
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Matrix Set
open scoped ENNReal

variable {ι : Type} [Fintype ι] {μ ν μ' ν' : Measure (ι → 𝔸)} {K U : Set (ι → 𝔸)} {u ξ : ι → 𝔸} {φ ψ : Test ι ℝ}

structure IsBump (K U : Set (ι → 𝔸)) (φ : Test ι ℝ) : Prop where
  nonneg (x) : 0 ≤ φ x
  le_one (x) : φ x ≤ 1
  eq_one {x} : x ∈ K → φ x = 1
  eq_zero {x} : x ∉ U → φ x = 0
  compact : HasCompactSupport φ

def box (R : ℝ) (q : ℚ) : Set (ι → 𝔸) := {x | ‖real x‖ ≤ R ∧ finite x ∈ lattice ι q}

theorem isCompact_box (R : ℝ) (q : ℚ) : IsCompact (box (ι := ι) R q) := by
  convert (split ι).symm.isCompact_preimage.2 ((isCompact_closedBall 0 R).prod (isCompact_lattice (q := q))) using 1
  ext x; exact and_congr_left' mem_closedBall_zero_iff.symm

theorem box_mem_nhds {R : ℝ} {q : ℚ} (r : 0 < R) (h : q ≠ 0) : box R q ∈ 𝓝 (0 : ι → 𝔸) := by
  have a := (continuous_real (ι := ι)).norm.tendsto' 0 0 (by simp)
  have b := (continuous_finite (ι := ι)).tendsto' 0 0 (by simp)
  exact (a.eventually (eventually_le_nhds r)).and (b ((isOpen_lattice h).mem_nhds (zero_mem _)))

theorem exists_box_subset (h : U ∈ 𝓝 0) : ∃ R > 0, ∃ N : ℕ, N ≠ 0 ∧ box R N ⊆ U := by
  obtain ⟨A, a, B, b, s⟩ := mem_nhds_prod_iff.1 ((split ι).continuous.tendsto' (0, 0) 0 rfl h)
  obtain ⟨R, r, a⟩ := Metric.nhds_basis_closedBall.mem_iff.1 a
  obtain ⟨N, n, b⟩ := (divisible_ne_zero.and (eventually_lattice_subset b)).exists
  exact ⟨R, r, N, n, fun x m => s (a := (real x, finite x)) ⟨a (mem_closedBall_zero_iff.2 m.1), b _ m.2⟩⟩

theorem exists_bump_nhds (h : U ∈ 𝓝 u) : ∃ K ∈ 𝓝 u, ∃ φ, IsBump K U φ := by
  obtain ⟨R, r, N, n, s⟩ := exists_box_subset ((continuous_id.add continuous_const).tendsto' 0 u (zero_add u) h)
  have n : (N : ℚ) ≠ 0 := mod_cast n
  let f : ContDiffBump (0 : Euc ι) := ⟨R / 2, R, half_pos r, half_lt_self r⟩
  let φ := Test.cell (f.hasCompactSupport.toSchwartzMap f.contDiff) 0 N
  classical
  have e (x) : φ x = if finite x ∈ lattice ι N then f (real x) else 0 := by rw [Test.cell_apply _ _ n, sub_zero]; congr
  have z (x) (m : x ∉ box R N) : φ x = 0 := by
    rw [e, ite_eq_right_iff]
    exact fun l => f.zero_of_le_dist (by simpa using (not_le.1 fun a => m ⟨a, l⟩).le)
  refine ⟨_, (continuous_id.sub continuous_const).tendsto' u 0 (sub_self u) (box_mem_nhds (half_pos r) n), Test.translate u φ, fun x => ?_, fun x => ?_,
    fun {x} m => ?_, fun {x} m => z _ fun b => m (by simpa using s b), ?_⟩
  · rw [Test.translate_apply, e]; split_ifs; exacts [f.nonneg, le_rfl]
  · rw [Test.translate_apply, e]; split_ifs; exacts [f.le_one, zero_le_one]
  · rw [Test.translate_apply, e]; exact (ite_eq_left m.2).trans (f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 m.1))
  · exact (HasCompactSupport.intro (isCompact_box R N) z).comp_homeomorph (Homeomorph.subRight u)

theorem exists_bump (c : IsCompact K) (o : IsOpen U) (h : K ⊆ U) : ∃ φ, IsBump K U φ := by
  refine c.induction_on (p := fun K => ∃ φ, IsBump K U φ) ⟨0, by simp, by simp, by simp, by simp, .zero⟩
    (fun _ _ s ⟨φ, b⟩ => ⟨φ, b.1, b.2, fun m => b.3 (s m), b.4, b.5⟩) (fun _ _ ⟨φ, a⟩ ⟨ψ, b⟩ => ?_) fun x m => ?_
  · have e (x) : (φ + ψ - φ.mul ψ) x = φ x + ψ x - φ x * ψ x := rfl
    refine ⟨φ + ψ - φ.mul ψ, fun x => ?_, fun x => ?_, ?_, fun m => by simp [a.4 m, b.4 m], (a.5.add b.5).sub (a.5.mul_right (f' := ψ))⟩
    · rw [e]; nlinarith [a.1 x, a.2 x, b.1 x, b.2 x]
    · rw [e]; nlinarith [a.1 x, a.2 x, b.1 x, b.2 x]
    · rintro x (m | m); exacts [by simp [a.3 m], by simp [b.3 m]]
  · obtain ⟨K, k, b⟩ := exists_bump_nhds (o.mem_nhds (h m))
    exact ⟨K, mem_nhdsWithin_of_mem_nhds k, b⟩

theorem exists_bump_at (h : U ∈ 𝓝 u) : ∃ φ, IsBump {u} U φ :=
  have ⟨_, k, φ, b⟩ := exists_bump_nhds h
  ⟨φ, b.1, b.2, fun m => b.3 (m ▸ mem_of_mem_nhds k), b.4, b.5⟩

def Integrates (μ : Measure (ι → 𝔸)) : Prop := ∀ φ : Test ι ℝ, Integrable φ μ

theorem IsBump.measure_le (b : IsBump K U φ) (i : Integrable φ μ) : μ K ≤ .ofReal (∫ x, φ x ∂μ) :=
  i.measure_le_integral (.of_forall b.1) fun _ m => (b.3 m).ge

theorem IsBump.le_measure (b : IsBump K U φ) (μ : Measure (ι → 𝔸)) : .ofReal (∫ x, φ x ∂μ) ≤ μ U :=
  integral_le_measure (fun x _ => b.2 x) fun _ m => (b.4 m).le

theorem Integrates.finite (i : Integrates μ) : IsFiniteMeasureOnCompacts μ :=
  ⟨fun K c => have ⟨φ, b⟩ := exists_bump c isOpen_univ (subset_univ K); (b.measure_le (i φ)).trans_lt ENNReal.ofReal_lt_top⟩

theorem le_of_test [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ φ : Test ι ℝ, (∀ x, 0 ≤ φ x) → HasCompactSupport φ → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff'.2 fun A => ?_
  rw [A.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun U s => le_iInf fun o => (measure_mono s).trans ?_
  rw [o.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K s => iSup_le fun c => ?_
  obtain ⟨φ, b⟩ := exists_bump c o s
  exact (b.measure_le (φ.continuous.integrable_of_hasCompactSupport b.5)).trans ((ENNReal.ofReal_le_ofReal (h φ b.1 b.5)).trans (b.le_measure ν))

theorem ext_of_test [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ φ : Test ι ℝ, (∀ x, 0 ≤ φ x) → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν :=
  (le_of_test fun φ a b => (h φ a b).le).antisymm (le_of_test fun φ a b => (h φ a b).ge)

theorem Integrates.ext (i : Integrates μ) (j : Integrates ν) (h : ∀ φ : Test ι ℝ, ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν :=
  have := i.finite; have := j.finite; ext_of_test fun φ _ _ => h φ

theorem Integrates.ext_lintegral (i : Integrates μ) (h : ∀ φ : Test ι ℝ, (∀ x, 0 ≤ φ x) → ∫⁻ x, .ofReal (φ x) ∂ν = .ofReal (∫ x, φ x ∂μ)) : μ = ν := by
  have j (φ : Test ι ℝ) (p : ∀ x, 0 ≤ φ x) : Integrable φ ν :=
    ⟨φ.continuous.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall p)).2 (by simp [h φ p])⟩
  have := i.finite
  have : IsFiniteMeasureOnCompacts ν :=
    ⟨fun K c => have ⟨φ, b⟩ := exists_bump c isOpen_univ (subset_univ K); (b.measure_le (j φ b.1)).trans_lt ENNReal.ofReal_lt_top⟩
  refine ext_of_test fun φ p _ => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (μ := ν) (.of_forall p) (j φ p).1, h φ p, ENNReal.toReal_ofReal (integral_nonneg p)]

theorem integral_map_add (φ : Test ι ℝ) : ∫ x, φ x ∂μ.map (u + ·) = ∫ x, Test.translate (-u) φ x ∂μ := by
  rw [integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]; simp [add_comm]

theorem Integrates.map_add (i : Integrates μ) (u) : Integrates (μ.map (u + ·)) := fun φ =>
  (integrable_map_measure φ.continuous.aestronglyMeasurable (by fun_prop)).2 ((i (Test.translate (-u) φ)).congr (.of_forall fun x => by simp [add_comm]))

theorem integral_translate_of_map (h : μ.map (u + ·) = μ) (φ : Test ι ℝ) : ∫ x, Test.translate u φ x ∂μ = ∫ x, φ x ∂μ := by
  conv_lhs => rw [← h, integral_map_add]
  simp

theorem continuous_mulVec (A : Matrix ι ι 𝔸) : Continuous (A *ᵥ ·) := continuous_const.matrix_mulVec continuous_id

theorem integral_map_mulVec [DecidableEq ι] (g : GL ι 𝔸) (φ : Test ι ℝ) : ∫ x, φ x ∂μ.map (g.1 *ᵥ ·) = ∫ x, (g⁻¹ • φ) x ∂μ := by
  rw [integral_map (continuous_mulVec _).aemeasurable φ.continuous.aestronglyMeasurable]; simp only [Test.act_apply, inv_inv]

theorem Integrates.map_mulVec [DecidableEq ι] (i : Integrates μ) (g : GL ι 𝔸) : Integrates (μ.map (g.1 *ᵥ ·)) := fun φ =>
  (integrable_map_measure φ.continuous.aestronglyMeasurable (continuous_mulVec _).aemeasurable).2 (i (g⁻¹ • φ))

theorem integrable_psi_mul (φ : Test ι ℝ) (ξ) : Integrable fun x => (psi (ξ ⬝ᵥ x) : ℂ) * φ x :=
  φ.integrable.ofReal.bdd_mul (c := 1) (continuous_coe_psi.comp (continuous_const.dotProduct continuous_id)).aestronglyMeasurable (by simp)

theorem re_psi_neg (a : 𝔸) : (psi (-a) : ℂ).re = (psi a : ℂ).re := by rw [← conj_psi, Complex.conj_re]

theorem integrable_re_psi_mul (φ : Test ι ℝ) (ξ) (a : 𝔸) : Integrable fun x => (psi (ξ ⬝ᵥ x + a) : ℂ).re * φ x :=
  φ.integrable.bdd_mul (c := 1) (Complex.continuous_re.comp (continuous_coe_psi.comp
    ((continuous_const.dotProduct continuous_id).add continuous_const))).aestronglyMeasurable (.of_forall fun _ => (Complex.abs_re_le_norm _).trans (by simp))

theorem mirror_eq_integral (φ : Test ι ℝ) (ξ) : Test.mirror φ ξ = ∫ x, (psi (ξ ⬝ᵥ x) : ℂ).re * φ x := by
  have := integral_re (integrable_psi_mul φ (-ξ))
  simp only [neg_dotProduct, RCLike.re_to_complex, Complex.re_mul_ofReal, re_psi_neg] at this
  exact this.symm

@[simp] theorem mirror_apply_neg (φ : Test ι ℝ) (ξ) : Test.mirror φ (-ξ) = Test.mirror φ ξ := by simp only [mirror_eq_integral, neg_dotProduct, re_psi_neg]

theorem mirror_of_neg (h : ∀ x, ψ x = φ (-x)) : Test.mirror ψ = Test.mirror φ := by
  ext ξ; rw [mirror_eq_integral, mirror_eq_integral, ← integral_neg_eq_self]; simp only [h, neg_neg, dotProduct_neg, re_psi_neg]

@[simp] theorem mirror_three (φ : Test ι ℝ) : Test.mirror (Test.mirror (Test.mirror φ)) = Test.mirror φ := by
  ext x; rw [Test.mirror_mirror]; simp

theorem mirror_translate (φ : Test ι ℝ) (u ξ) : Test.mirror (Test.translate u φ) ξ = ∫ x, (psi (ξ ⬝ᵥ x + ξ ⬝ᵥ u) : ℂ).re * φ x := by
  rw [mirror_eq_integral, ← integral_add_right_eq_self _ u]; simp only [Test.translate_apply, add_sub_cancel_right, dotProduct_add]

theorem mirror_translate_of_psi (h : psi (ξ ⬝ᵥ u) = 1) (φ : Test ι ℝ) : Test.mirror (Test.translate u φ) ξ = Test.mirror φ ξ := by
  rw [mirror_translate, mirror_eq_integral]; simp only [AddChar.map_add_eq_mul, h, mul_one]

theorem mirror_translate_add (φ : Test ι ℝ) (u ξ) :
    Test.mirror (Test.translate u φ) ξ + Test.mirror (Test.translate (-u) φ) ξ = 2 * (psi (ξ ⬝ᵥ u) : ℂ).re * Test.mirror φ ξ := by
  rw [mirror_translate, mirror_translate, mirror_eq_integral, ← integral_add (integrable_re_psi_mul ..) (integrable_re_psi_mul ..), ← integral_const_mul]
  congr with x
  simp only [coe_psi_add, dotProduct_neg, ← conj_psi, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

structure IsTransform (μ ν : Measure (ι → 𝔸)) : Prop where
  left : Integrates μ
  right : Integrates ν
  eq (φ : Test ι ℝ) : ∫ x, Test.mirror φ x ∂μ = ∫ x, φ x ∂ν
  eq' (φ : Test ι ℝ) : ∫ x, Test.mirror φ x ∂ν = ∫ x, φ x ∂μ

namespace IsTransform

theorem symm (h : IsTransform μ ν) : IsTransform ν μ := ⟨h.2, h.1, h.4, h.3⟩

theorem map_add_iff (h : IsTransform μ ν) : μ.map (u + ·) = μ ↔ ∀ᵐ ξ ∂ν, psi (ξ ⬝ᵥ u) = 1 := by
  refine ⟨fun e => ?_, fun e => (h.left.map_add u).ext h.left fun φ => ?_⟩
  · have key (k : ℕ) : ∀ᵐ ξ ∂ν, ξ ∈ compactCovering _ k → psi (ξ ⬝ᵥ u) = 1 := by
      obtain ⟨χ, b⟩ := exists_bump (isCompact_compactCovering (ι → 𝔸) k) isOpen_univ (subset_univ _)
      let φ := Test.mirror χ
      let θ := φ - Test.translate u φ + (φ - Test.translate (-u) φ)
      have a : ∫ ξ, Test.mirror θ ξ ∂ν = 0 := by
        rw [h.eq']; simp only [θ, Test.add_apply]
        rw [integral_add (h.left _) (h.left _)]; simp only [Test.sub_apply]
        rw [integral_sub (h.left _) (h.left _), integral_sub (h.left _) (h.left _), integral_translate_of_map e, ← integral_map_add, e]; simp
      have f (ξ) : Test.mirror θ ξ = (1 - (psi (ξ ⬝ᵥ u) : ℂ).re) * (χ ξ + χ (-ξ)) := by
        have := mirror_translate_add φ u ξ
        simp only [θ, φ, map_add, map_sub, Test.add_apply, Test.sub_apply, Test.mirror_mirror] at this ⊢; linarith
      have l (ξ) : (psi (ξ ⬝ᵥ u) : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (by simp)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ξ => (mul_nonneg (sub_nonneg.2 (l ξ)) (add_nonneg (b.1 ξ) (b.1 (-ξ)))).trans (f ξ).ge)
        (h.right _)).1 a] with ξ z m
      rw [f, b.3 m] at z
      have r : (psi (ξ ⬝ᵥ u) : ℂ).re = 1 := by have := (mul_eq_zero.1 z).resolve_right (by linarith [b.1 (-ξ)]); linarith
      exact Circle.ext (Complex.ext r (Complex.abs_re_eq_norm.1 (by simp [r])))
    filter_upwards [ae_all_iff.2 key] with ξ a
    exact (exists_mem_compactCovering ξ).elim a
  · rw [integral_map_add, ← h.eq', ← h.eq']
    exact integral_congr_ae (e.mono fun ξ a => mirror_translate_of_psi (by rw [dotProduct_neg, AddChar.map_neg_eq_inv, a, inv_one]) φ)

theorem map_add_iff_support (h : IsTransform μ ν) : μ.map (u + ·) = μ ↔ ∀ ξ ∈ ν.support, psi (ξ ⬝ᵥ u) = 1 :=
  h.map_add_iff.trans ⟨fun a => Measure.support_subset_of_isClosed (isClosed_eq (continuous_psi.comp (continuous_id.dotProduct continuous_const)) continuous_const) a,
    fun a => mem_of_superset Measure.support_mem_ae a⟩

theorem nonneg (h : IsTransform μ ν) (p : ∀ ξ, (∀ u, μ.map (u + ·) = μ → psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) : 0 ≤ ∫ x, φ x ∂μ :=
  h.eq' φ ▸ integral_nonneg_of_ae (mem_of_superset Measure.support_mem_ae fun ξ m => p ξ fun _ e => h.map_add_iff_support.1 e ξ m)

end IsTransform

end Grand.Chain
