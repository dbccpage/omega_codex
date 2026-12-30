import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.CramerCancellation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z Filter Topology
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation
variable {J : Type} [Fintype J] [DecidableEq J]

theorem dom_add {X Y : J → J → ℂ} (hX : X ∈ Dom J) (hY : Y ∈ Dom J) : X + Y ∈ Dom J :=
  (dom_iff _).2 fun x hx => by rw [hermitianPartForm_add]; exact add_pos ((dom_iff _).1 hX x hx) ((dom_iff _).1 hY x hx)

def CombinationAsFunction {I : Type} [Fintype I] (H : I → Matrix J J ℂ) (t : I → ℝ) : J → J → ℂ := T H t
def MatrixAsFunction {I : Type} (H : I → Matrix J J ℂ) (k : I) : J → J → ℂ := H k

theorem continuous_combinationAsFunction {I : Type} [Fintype I] (H : I → Matrix J J ℂ) : Continuous (CombinationAsFunction H) := continuous_T H

theorem D_eq {α : Frac J} {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ) (i : Fin (g + 1)) (t : Fin (g + 1) → ℝ) :
    D α o H i t = deriv (fun s : ℂ => theta α (CombinationAsFunction H t + s • MatrixAsFunction H i) (FaceMatrixFamily o H i)) 0 := rfl

variable [Nonempty J]

theorem Tf_mem_dom {I : Type} [Fintype I] {H : I → Matrix J J ℂ} (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) {t : I → ℝ}
    (ht : ∀ k, 0 ≤ t k) (k0 : I) (hk0 : 0 < t k0) : CombinationAsFunction H t ∈ Dom J :=
  dom_sum (fun k => (H k : J → J → ℂ)) hH t ht k0 hk0

theorem T_dom {I : Type} [Fintype I] {H : I → Matrix J J ℂ} (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) {t : I → ℝ}
    (ht : ∀ k, 0 ≤ t k) (k0 : I) (hk0 : 0 < t k0) : (T H t : J → J → ℂ) ∈ Dom J :=
  dom_sum (fun k => (H k : J → J → ℂ)) hH t ht k0 hk0

theorem D_meas (h1 : T1a) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (i : Fin (g + 1)) :
    AEStronglyMeasurable (D α o H i) (volume.restrict {t : Fin (g + 1) → ℝ | ∀ k, 0 < t k}) := by
  have ms : MeasurableSet {t : Fin (g + 1) → ℝ | ∀ k, 0 < t k} := ArtinSoluble.L.Op.Th.measurableSet_orth (I := Fin (g + 1))
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by
    have : (0 : ℝ) < n + 1 := by positivity
    exact one_div_pos.2 this
  set φ : (Fin (g + 1) → ℝ) → ℂ → ℂ := fun t s => theta α (CombinationAsFunction H t + s • MatrixAsFunction H i) (FaceMatrixFamily o H i) with hφ
  have cont : ∀ c : ℝ, 0 ≤ c → ContinuousOn (fun t => φ t c) {t : Fin (g + 1) → ℝ | ∀ k, 0 < t k} := fun c hc =>
    (theta_cont h1 hα).comp (f := fun t : Fin (g + 1) → ℝ => (CombinationAsFunction H t + (c : ℂ) • MatrixAsFunction H i, FaceMatrixFamily o H i))
      (((continuous_combinationAsFunction H).add continuous_const).prodMk continuous_const).continuousOn fun t ht => ⟨by
        rcases hc.lt_or_eq with hc | hc
        · exact dom_add (Tf_mem_dom hH (fun k => (ht k).le) 0 (ht 0)) (dom_smul (hH i) hc)
        · rw [← hc]; simpa using Tf_mem_dom hH (fun k => (ht k).le) 0 (ht 0), Set.mem_univ _⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) t => ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ))⁻¹ • (φ t (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) - φ t ((0 : ℝ) : ℂ)))
    (fun n => ?_) (ae_restrict_of_forall_mem ms fun t ht => ?_)
  · exact ((continuousOn_const (c := ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ))⁻¹)).mul ((cont _ (hpos n).le).sub (cont 0 le_rfl))).aestronglyMeasurable ms
  · have hX : CombinationAsFunction H t + (0 : ℂ) • MatrixAsFunction H i ∈ Dom J := by
      simpa using Tf_mem_dom hH (fun k => (ht k).le) 0 (ht 0)
    have hd := (theta_diffAt h1 hα (FaceMatrixFamily o H i) hX).hasDerivAt
    have sl := (hasDerivAt_iff_tendsto_slope_zero.1 hd)
    have hz : Tendsto (fun n : ℕ => ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Complex.ofReal_zero] at this
        exact this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact (hpos n).ne'
    have := sl.comp hz
    simp only [zero_add] at this
    rw [D_eq]
    simpa [hφ, Function.comp_def] using this

theorem simplex_nbhd {I : Type} [Fintype I] (H : I → Matrix J J ℂ) (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J)
    (B : J → J → ℂ) : ∃ ρ > 0, (fun p : (I → ℝ) × ℂ => CombinationAsFunction H p.1 + p.2 • B) '' (stdSimplex ℝ I ×ˢ Metric.closedBall 0 ρ)
      ⊆ Dom J := by
  have sc : IsCompact ((fun τ => CombinationAsFunction H τ) '' stdSimplex ℝ I) := simplex_compact H
  have sd : (fun τ => CombinationAsFunction H τ) '' stdSimplex ℝ I ⊆ Dom J := simplex_dom H hH
  obtain ⟨δ, δ0, hδ⟩ := sc.exists_thickening_subset_open dom_open sd
  refine ⟨δ / (2 * (‖B‖ + 1)), by positivity, ?_⟩
  rintro _ ⟨⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩
  refine hδ (Metric.mem_thickening_iff.2 ⟨_, ⟨τ, hτ, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  simp only [add_sub_cancel_left, norm_smul]
  rw [mem_closedBall_zero_iff] at hw
  calc ‖w‖ * ‖B‖ ≤ δ / (2 * (‖B‖ + 1)) * (‖B‖ + 1) := by gcongr; linarith
    _ = δ / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (‖B‖ + 1) ≠ 0)]
    _ < δ := by linarith

theorem D_bound (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (i : Fin (g + 1)) : ∃ K : ℝ, ∀ t : Fin (g + 1) → ℝ, (∀ k, 0 < t k) →
      ‖D α o H i t‖ ≤ K * P t := by
  obtain ⟨ρ, ρ0, hρ⟩ := simplex_nbhd H hH (MatrixAsFunction H i)
  have cK : IsCompact ((fun p : (Fin (g + 1) → ℝ) × ℂ => CombinationAsFunction H p.1 + p.2 • MatrixAsFunction H i) ''
      (stdSimplex ℝ (Fin (g + 1)) ×ˢ Metric.closedBall 0 ρ)) :=
    ((isCompact_stdSimplex ℝ _).prod (isCompact_closedBall 0 ρ)).image
      (((continuous_combinationAsFunction H).comp continuous_fst).add (continuous_snd.smul continuous_const))
  set M := 2 * Fintype.card (Fin (g + 1)) + 1
  obtain ⟨c, c0, hc⟩ := kb h1 h2 hα hρ cK M
  set A := FaceMatrixFamily o H i
  refine ⟨c * ‖A‖ ^ Fintype.card J / ρ * 4 ^ Fintype.card (Fin (g + 1)), fun t ht => ?_⟩
  set r := ∑ k, t k
  have hr : 0 < r := Finset.sum_pos (fun k _ => ht k) Finset.univ_nonempty
  set τ := fun k => t k / r
  have hτ : τ ∈ stdSimplex ℝ (Fin (g + 1)) := simplex_mem ht hr
  have e : ∀ s : ℂ, CombinationAsFunction H t + s • MatrixAsFunction H i = r • (CombinationAsFunction H τ + (s / (r : ℂ)) • MatrixAsFunction H i) := fun s => by
    rw [show CombinationAsFunction H t = r • CombinationAsFunction H τ from T_scale H t hr.ne', smul_add]
    congr 1
    ext a b
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    field_simp
  have mem : ∀ s : ℂ, ‖s‖ ≤ ρ * r → CombinationAsFunction H τ + (s / (r : ℂ)) • MatrixAsFunction H i ∈
      (fun p : (Fin (g + 1) → ℝ) × ℂ => CombinationAsFunction H p.1 + p.2 • MatrixAsFunction H i) ''
        (stdSimplex ℝ (Fin (g + 1)) ×ˢ Metric.closedBall 0 ρ) := fun s hs =>
    ⟨(τ, s / r), ⟨hτ, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; exact hs⟩, rfl⟩
  have hR : 0 < ρ * r := mul_pos ρ0 hr
  have cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := c * ‖A‖ ^ Fintype.card J * TwoSidedDecayWeight M r)
    (f := fun s : ℂ => theta α (CombinationAsFunction H t + s • MatrixAsFunction H i) A) hR
    (DifferentiableOn.diffContOnCl (by
      rw [closure_ball 0 hR.ne']
      intro s hs
      refine (theta_diffAt h1 hα A ?_).differentiableWithinAt
      rw [e s]
      exact dom_smul (hρ (mem s (mem_closedBall_zero_iff.1 hs))) hr))
    (fun s hs => by
      show ‖theta α (CombinationAsFunction H t + s • MatrixAsFunction H i) A‖ ≤ _
      rw [e s]
      exact hc _ (mem s (mem_sphere_zero_iff_norm.1 hs).le) A r hr)
  have w := (weight M le_rfl t ht).2
  calc ‖D α o H i t‖ ≤ c * ‖A‖ ^ Fintype.card J * TwoSidedDecayWeight M r / (ρ * r) := by rw [D_eq]; exact cauchy
    _ ≤ c * ‖A‖ ^ Fintype.card J * (r * (4 ^ Fintype.card (Fin (g + 1)) * P t)) / (ρ * r) := by
        gcongr
    _ = _ := by field_simp

theorem D_integrable (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (i : Fin (g + 1)) : Integrable (D α o H i) (ArtinSoluble.L.Op.Th.orth (Fin (g + 1))) := by
  rw [← ArtinSoluble.L.Op.Th.orth_eq]
  obtain ⟨K, hK⟩ := D_bound h1 h2 hα o H hH i
  have ms : MeasurableSet {t : Fin (g + 1) → ℝ | ∀ k, 0 < t k} := ArtinSoluble.L.Op.Th.measurableSet_orth (I := Fin (g + 1))
  exact Integrable.mono' (integrable_P.const_mul K).integrableOn (D_meas h1 hα o H hH i)
    (ae_restrict_of_forall_mem ms fun t ht => hK t ht)

end ArtinGaloisProofs.GaussianCocycleRelation
