import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.LengthFiltration
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

def IsLengthGraded (Φ : MvPowerSeries B.P (W.K → ℂ)) : Prop :=
  ∀ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) → MvPowerSeries.coeff μ Φ ∈ W.LenK i (len μ)

variable {W i}

theorem const_mem (hq : ∀ v, 1 ≤ B.q v) (c : ℂ) (μ : B.P →₀ ℕ) : (fun _ => c : W.K → ℂ) ∈ W.LenK i (len μ) := by
  have : (fun _ => c : W.K → ℂ) = c • (1 : W.K → ℂ) := by funext g; simp
  rw [this]
  exact Submodule.smul_mem _ _ (lengthFiltration_mono₂ W i (by exact_mod_cast one_le_len hq μ) (one_mem_lengthFiltration_one W i))

theorem gr_mul {Φ Ψ : MvPowerSeries B.P (W.K → ℂ)} (hΦ : IsLengthGraded W i Φ) (hΨ : IsLengthGraded W i Ψ) : IsLengthGraded W i (Φ * Ψ) := by
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hs : ∀ ν : B.P →₀ ℕ, ν ≤ μ → ∀ p ∈ ν.support, pl p ∉ W.S := fun ν hν p hp =>
    hμ p (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp (by have := hν p; omega))
  have h := mul_mem_lengthFiltration_mul W i (by positivity) (by positivity) (hΦ x.1 (hs _ (hx ▸ le_self_add)))
    (hΨ x.2 (hs _ (hx ▸ le_add_self)))
  rw [← hx, len_add]; push_cast; exact h

theorem gr_one (hq : ∀ v, 1 ≤ B.q v) : IsLengthGraded W i 1 := by
  intro μ _
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact const_mem hq 1 μ
  · exact zero_mem _

theorem gr_pow (hq : ∀ v, 1 ≤ B.q v) {Φ : MvPowerSeries B.P (W.K → ℂ)} (h : IsLengthGraded W i Φ) : ∀ n : ℕ, IsLengthGraded W i (Φ ^ n)
  | 0 => by rw [pow_zero]; exact gr_one hq
  | n + 1 => by rw [pow_succ]; exact gr_mul (gr_pow hq h n) h

theorem gr_sub {Φ Ψ : MvPowerSeries B.P (W.K → ℂ)} (hΦ : IsLengthGraded W i Φ) (hΨ : IsLengthGraded W i Ψ) : IsLengthGraded W i (Φ - Ψ) := by
  intro μ hμ
  rw [map_sub]
  exact sub_mem (hΦ μ hμ) (hΨ μ hμ)

theorem gr_smul (c : ℂ) {Φ : MvPowerSeries B.P (W.K → ℂ)} (hΦ : IsLengthGraded W i Φ) : IsLengthGraded W i (c • Φ) := by
  intro μ hμ
  change c • MvPowerSeries.coeff μ Φ ∈ _
  exact Submodule.smul_mem _ c (hΦ μ hμ)

theorem gr_lin : IsLengthGraded W i (lin fun p (g : W.K) => W.x i p g) := by
  intro μ hμ
  change (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then (fun g : W.K => W.x i p g) else 0) ∈ _
  refine Submodule.sum_mem _ fun p hp => ?_
  split_ifs with he
  · refine Submodule.subset_span ⟨μ, hμ, le_rfl, ?_⟩
    rw [he]; funext g; simp [mono]
  · exact zero_mem _

theorem gr_quad (hq : ∀ v, 1 ≤ B.q v) : IsLengthGraded W i (quad : MvPowerSeries B.P (W.K → ℂ)) := by
  intro μ _
  change (∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : W.K → ℂ) else 0) ∈ _
  refine Submodule.sum_mem _ fun p _ => ?_
  split_ifs
  · exact const_mem hq 1 μ
  · exact zero_mem _

theorem gr_mexp_of_gr (hq : ∀ v, 1 ≤ B.q v) {L : MvPowerSeries B.P (W.K → ℂ)} (hL : IsLengthGraded W i L) : IsLengthGraded W i (powerSeriesExp L) := by
  intro μ hμ
  change (∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k)) ∈ _
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (gr_pow hq hL k μ hμ)

theorem coeff_quadraticExpSeries_mem (hq : ∀ v, 1 ≤ B.q v) (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∉ W.S) :
    MvPowerSeries.coeff μ (QuadraticExpSeries fun p (g : W.K) => W.x i p g) ∈ W.LenK i (len μ) :=
  gr_mexp_of_gr hq (gr_sub gr_lin (gr_smul _ (gr_quad hq))) μ hμ

variable (W i)

theorem meanTr_sum [IsFiniteMeasure W.μK] (hp : ∀ p : B.P, nm (bar p) = nm p ∧ 2 ≤ nm p) (t : ℕ) (F : Finset B.P)
    (hF : ∀ p : B.P, p ∈ F ↔ (nm p : ℝ) ≤ t) {ι : Type} (s : Finset ι) (c : ι → ℂ) (φ : ι → W.K → ℂ)
    (hφ : ∀ j ∈ s, Measurable (φ j) ∧ ∃ M, ∀ g, ‖φ j g‖ ≤ M) (a : B.P → ℂ) :
    W.meanTr i (∑ j ∈ s, c j • φ j) t a = ∑ j ∈ s, c j * W.meanTr i (φ j) t a := by
  simp only [ArtinGaloisProofs.A6Mean.tr_eq W i _ t F hF hp a]
  have hE : Measurable fun g => exp (∑ p : F, a p * W.x i p g) :=
    Complex.measurable_exp.comp (Finset.measurable_sum (f := fun (p : F) g => a p * W.x i p g) Finset.univ
      fun p _ => (ArtinGaloisProofs.A6Mean.x_meas W i p.1).const_mul (a p.1))
  have hEb : ∀ g, ‖exp (∑ p : F, a p * W.x i p g)‖ ≤ Real.exp (∑ p : F, ‖a p‖ * (2 * W.n + 2)) := by
    intro g
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ => ?_)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ArtinGaloisProofs.hCS.x_le W i p g) (norm_nonneg _)
  have hint : ∀ j ∈ s, Integrable (fun g => φ j g * exp (∑ p : F, a p * W.x i p g)) W.μK := by
    intro j hj
    obtain ⟨hm, M, hM⟩ := hφ j hj
    refine Integrable.of_bound (hm.mul hE).aestronglyMeasurable (M * Real.exp (∑ p : F, ‖a p‖ * (2 * W.n + 2)))
      (Eventually.of_forall fun g => ?_)
    rw [norm_mul]
    exact mul_le_mul (hM g) (hEb g) (norm_nonneg _) ((norm_nonneg _).trans (hM g))
  have he : (fun g => (∑ j ∈ s, c j • φ j) g * exp (∑ p : F, a p * W.x i p g)) =
      fun g => ∑ j ∈ s, c j * (φ j g * exp (∑ p : F, a p * W.x i p g)) := by
    funext g
    rw [Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  rw [he, integral_finsetSum _ fun j hj => (hint j hj).const_mul _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_assoc]

theorem compactMean_sum_smul [IsFiniteMeasure W.μK] (hp : ∀ p : B.P, nm (bar p) = nm p ∧ 2 ≤ nm p)
    (hFt : ∀ t : ℕ, ∃ F : Finset B.P, ∀ p : B.P, p ∈ F ↔ (nm p : ℝ) ≤ t)
    {ι : Type} (s : Finset ι) (c : ι → ℂ) (φ : ι → W.K → ℂ)
    (hφ : ∀ j ∈ s, Measurable (φ j) ∧ ∃ M, ∀ g, ‖φ j g‖ ≤ M) (a : B.P → ℂ)
    (hT : ∀ j ∈ s, Tendsto (fun t : ℕ => W.meanTr i (φ j) t a) atTop (𝓝 (W.placewiseMean i (φ j) a)))
    (hT' : Tendsto (fun t : ℕ => W.meanTr i (∑ j ∈ s, c j • φ j) t a) atTop
      (𝓝 (W.placewiseMean i (∑ j ∈ s, c j • φ j) a))) :
    W.placewiseMean i (∑ j ∈ s, c j • φ j) a = ∑ j ∈ s, c j * W.placewiseMean i (φ j) a := by
  refine tendsto_nhds_unique hT' ((tendsto_finsetSum _ fun j hj => (hT j hj).const_mul (c j)).congr fun t => ?_)
  obtain ⟨F, hF⟩ := hFt t
  exact (meanTr_sum W i hp t F hF s c φ hφ a).symm

end ArtinGaloisProofs.MeanCutContour
