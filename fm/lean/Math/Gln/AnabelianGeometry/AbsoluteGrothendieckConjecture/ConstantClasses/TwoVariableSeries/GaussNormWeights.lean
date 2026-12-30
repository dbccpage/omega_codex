import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.MvPowerSeriesEquiv
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.CoefficientOperations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

theorem tendsto_cofinite_zero_iff_finite {α : Type*} (u : α → ℝ) (hu : ∀ x, 0 ≤ u x) :
    Tendsto u cofinite (𝓝 0) ↔ ∀ ε > 0, {x | ε ≤ u x}.Finite := by
  constructor
  · intro h ε hε
    have := Filter.eventually_cofinite.mp (h.eventually (gt_mem_nhds hε))
    simpa [not_lt] using this
  · intro h
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun x => ha.trans_le (hu x),
      fun a ha => Filter.eventually_cofinite.mpr ?_⟩
    simpa [not_lt] using h a ha

theorem iSup_eq_iSup_of_zero_or_mem_range {α β : Type*} [Nonempty β] (u : α → ℝ) (v : β → ℝ) (hv : ∀ y, 0 ≤ v y)
    (h1 : ∀ x, u x = 0 ∨ ∃ y, v y = u x) (h2 : ∀ y, ∃ x, u x = v y) : iSup u = iSup v := by
  have : Nonempty α := by obtain ⟨y⟩ := ‹Nonempty β›; obtain ⟨x, _⟩ := h2 y; exact ⟨x⟩
  by_cases hb : BddAbove (Set.range v)
  · have hb' : BddAbove (Set.range u) := by
      obtain ⟨M, hM⟩ := hb
      refine ⟨max 0 M, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases h1 x with h | ⟨y, hy⟩
      · rw [h]; exact le_max_left _ _
      · rw [← hy]; exact (hM ⟨y, rfl⟩).trans (le_max_right _ _)
    refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun y => ?_)
    · rcases h1 x with h | ⟨y, hy⟩
      · rw [h]; exact Real.iSup_nonneg hv
      · rw [← hy]; exact le_ciSup hb y
    · obtain ⟨x, hx⟩ := h2 y
      rw [← hx]; exact le_ciSup hb' x
  · have hb' : ¬ BddAbove (Set.range u) := by
      rintro ⟨M, hM⟩
      refine hb ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := h2 y
      rw [← hx]; exact hM ⟨x, rfl⟩
    rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

section Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r ρ : ℝ}

theorem norm_planeCoeff_mul_pow_nonneg (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (f : IteratedPowerSeries K) (q : ℕ × ℕ) :
    0 ≤ ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2 :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (pow_nonneg hρ _)

theorem T2_bdd {f : IteratedPowerSeries K} (hf : T2 r ρ f) :
    BddAbove (Set.range fun q : ℕ × ℕ => ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2) :=
  hf.bddAbove_range_of_cofinite

theorem g2_nonneg (hr : 0 < r) (hρ : 0 < ρ) (f : IteratedPowerSeries K) : 0 ≤ g2 r ρ f :=
  Real.iSup_nonneg (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le f)

theorem g2_le (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) (i j : ℕ) :
    ‖co f i j‖ * r ^ i * ρ ^ j ≤ g2 r ρ f :=
  le_ciSup (T2_bdd hf) (i, j)

theorem g2_neg (f : IteratedPowerSeries K) : g2 r ρ (-f) = g2 r ρ f := by
  simp [g2, co]

theorem norm_co_io2 (f : IteratedPowerSeries K) (i j : ℕ) : ‖co (io2 f) i j‖ = ‖co f i j‖ := by
  rw [planeCoeff_planeInvolution, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem twoVarTate_planeInvolution_iff_and_gaussNorm (f : IteratedPowerSeries K) : (T2 r ρ (io2 f) ↔ T2 r ρ f) ∧ g2 r ρ (io2 f) = g2 r ρ f := by
  simp [T2, g2, norm_co_io2]

theorem twoVarTate_coeffMapRescale_iff_and_gaussNorm {σ : K →+* K} {c : K} (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hc : ‖c‖ = 1) (f : IteratedPowerSeries K) :
    (T2 r ρ (coeffMapRescale σ c f) ↔ T2 r ρ f) ∧ g2 r ρ (coeffMapRescale σ c f) = g2 r ρ f := by
  have h : ∀ i j, ‖co (coeffMapRescale σ c f) i j‖ = ‖co f i j‖ := fun i j => by
    rw [planeCoeff_coeffMapRescale, norm_mul, norm_pow, hc, one_pow, one_mul, hσ]
  simp [T2, g2, h]

theorem radii_fin_two_pos (hr : 0 < r) (hρ : 0 < ρ) : ∀ i, 0 < (![r, ρ] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> simp [hr, hρ]

def finsuppTwoEquivProd : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
  toFun n := (n 0, n 1)
  invFun q := Finsupp.single 0 q.1 + Finsupp.single 1 q.2
  left_inv n := finsupp_fin_two_single_add_single n
  right_inv q := by simp

theorem finsupp_prod_pow_fin_two (n : Fin 2 →₀ ℕ) : n.prod (fun i e => (![r, ρ] : Fin 2 → ℝ) i ^ e) = r ^ n 0 * ρ ^ n 1 := by
  rw [Finsupp.prod_fintype _ _ (fun i => by simp), Fin.prod_univ_two]
  simp

theorem weightedCoeffNorm_toPl (f : MvPowerSeries (Fin 2) K) (n : Fin 2 →₀ ℕ) :
    ‖co (toPlaneSeries f) (finsuppTwoEquivProd n).1 (finsuppTwoEquivProd n).2‖ * r ^ (finsuppTwoEquivProd n).1 * ρ ^ (finsuppTwoEquivProd n).2 =
      ‖MvPowerSeries.coeff n f‖ * n.prod (fun i e => (![r, ρ] : Fin 2 → ℝ) i ^ e) := by
  rw [finsupp_prod_pow_fin_two, doubleCoeff_toPl]
  simp only [finsuppTwoEquivProd, Equiv.coe_fn_mk, finsupp_fin_two_single_add_single]
  ring

theorem T2_iff (hr : 0 < r) (hρ : 0 < ρ) (f : MvPowerSeries (Fin 2) K) :
    (T2 r ρ (toPlaneSeries f) ↔ f ∈ polyradiusTateAlgebra K 2 ![r, ρ]) ∧ g2 r ρ (toPlaneSeries f) = polyradiusGaussNorm ![r, ρ] f := by
  set w : ℕ × ℕ → ℝ := fun q => ‖co (toPlaneSeries f) q.1 q.2‖ * r ^ q.1 * ρ ^ q.2 with hw
  have hcomp : (w ∘ finsuppTwoEquivProd) = fun n => ‖MvPowerSeries.coeff n f‖ * n.prod (fun i e => (![r, ρ] : Fin 2 → ℝ) i ^ e) :=
    funext fun n => weightedCoeffNorm_toPl f n
  constructor
  · show Tendsto w cofinite (𝓝 0) ↔ Tendsto _ cofinite (𝓝 0)
    rw [← hcomp]
    constructor
    · intro h; exact h.comp finsuppTwoEquivProd.injective.tendsto_cofinite
    · intro h
      have := h.comp finsuppTwoEquivProd.symm.injective.tendsto_cofinite
      simpa [Function.comp_def] using this
  · show (⨆ q, w q) = ⨆ n, ‖MvPowerSeries.coeff n f‖ * n.prod (fun i e => (![r, ρ] : Fin 2 → ℝ) i ^ e)
    rw [← hcomp]
    exact (finsuppTwoEquivProd.iSup_comp (g := w)).symm

end Gauss
end
end AbsoluteGrothendieck.ConstantClassPlane
