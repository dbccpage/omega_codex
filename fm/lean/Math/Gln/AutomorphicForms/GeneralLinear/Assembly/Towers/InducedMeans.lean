import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

variable {K : Type} [Field K] [NumberField K]

def degreeOnePlaceSum (T : Pl ℚ → Finset (Pl K)) (φ : Pl K → ℂ) (w : Pl ℚ) : ℂ := ∑ v ∈ T w, if HasResidueDegreeOne ℚ v then φ v else 0

variable {T : Pl ℚ → Finset (Pl K)} (hT : ∀ w v, v ∈ T w ↔ v.under (𝓞 ℚ) = w)

theorem bounded_ite_zero {φ : Pl K → ℂ} (h : Bd φ) (P : Pl K → Prop) : Bd fun v => if P v then φ v else 0 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun v => ?_⟩
  dsimp only
  split_ifs
  exacts [hC v, norm_zero.trans_le ((norm_nonneg _).trans (hC v))]

include hT

theorem mean_degreeOnePlaceSum {φ : Pl K → ℂ} (h : Bd φ) {σ : ℝ} (hσ : 1 < σ) : mean ∅ (degreeOnePlaceSum T φ) σ = mean ∅ (fun v => if HasResidueDegreeOne ℚ v then φ v else 0) σ := by
  rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, ← ((summable_mul_dirichletMeanWeight (bounded_ite_zero h (HasResidueDegreeOne ℚ)) hσ).hasSum.tsum_fiberwise fun v : Pl K => v.under (𝓞 ℚ)).tsum_eq]
  congr 2
  funext w
  have e : (fun v : Pl K => v.under (𝓞 ℚ)) ⁻¹' {w} = (T w : Set (Pl K)) := by ext v; simp [hT]
  rw [e, Finset.tsum_subtype' (T w) fun v => (if HasResidueDegreeOne ℚ v then φ v else 0) * (dirichletMeanWeight σ v : ℝ), degreeOnePlaceSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  split_ifs with h1
  · have := ((numberFieldPlaces_aux_holds ℚ K).2.2 v).2
    rw [show v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from h1, pow_one, (hT w v).1 hv] at this
    simp only [dirichletMeanWeight, this]
  · simp

theorem hasDirichletMean_degreeOnePlaceSum_iff (dg : DegreeOnePlaceRules K) {φ : Pl K → ℂ} (h : Bd φ) (c : ℂ) : HasDirichletMean₂ (degreeOnePlaceSum T φ) c ↔ HasDirichletMean₂ φ c := by
  have e : mean ∅ (degreeOnePlaceSum T φ) =ᶠ[𝓝[>] 1] mean ∅ fun v => if HasResidueDegreeOne ℚ v then φ v else 0 := by
    filter_upwards [self_mem_nhdsWithin] with σ h1 using mean_degreeOnePlaceSum hT h h1
  refine (tendsto_congr' e).trans ⟨fun m => ?_, fun m => ?_⟩
  · have b := bounded_ite_zero h fun v => ¬ HasResidueDegreeOne ℚ v
    have := hasDirichletMean_add (bounded_ite_zero h (HasResidueDegreeOne ℚ)) b m (dg.small _ b (.of_forall fun v hv => by simp [hv]))
    rw [add_zero] at this
    convert this using 1
    funext v
    by_cases hv : HasResidueDegreeOne ℚ v <;> simp [hv]
  · have b := bounded_ite_zero (φ := -φ) (h.imp fun C hC v => by simpa using hC v) fun v => ¬ HasResidueDegreeOne ℚ v
    have := hasDirichletMean_add h b m (dg.small _ b (.of_forall fun v hv => by simp [hv]))
    rw [add_zero] at this
    change HasDirichletMean₂ _ c
    convert this using 1
    funext v
    by_cases hv : HasResidueDegreeOne ℚ v <;> simp [hv]

theorem inductionToRat_eq_sum_nthRoots (α : Sys K) (w : Pl ℚ) : inductionToRat α w = ∑ v ∈ T w, (α v).bind (Polynomial.nthRoots (v.asIdeal.inertiaDeg (𝓞 ℚ))) := by
  have e : {v : Pl K | v.under (𝓞 ℚ) = w} = (T w : Set (Pl K)) := by ext v; simp [hT]
  rw [inductionToRat, WhittakerExponentBound.ind, e, finsum_mem_coe_finset]

theorem trace_inductionToRat (α : Sys K) : tr (inductionToRat α) = degreeOnePlaceSum T (tr α) := by
  funext w
  rw [tr, inductionToRat_eq_sum_nthRoots hT, Multiset.sum_sum, degreeOnePlaceSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have r : ∀ z : ℂ, (Polynomial.nthRoots (v.asIdeal.inertiaDeg (𝓞 ℚ)) z).sum = if HasResidueDegreeOne ℚ v then z else 0 := fun z => by
    have := eisenstein_sums_aux_two _ 1 z ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1 one_pos
    simp only [pow_one, Multiset.map_id', Nat.dvd_one] at this
    rw [this]
    by_cases hv : HasResidueDegreeOne ℚ v
    · have e : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := hv
      simp [hv, e]
    · rw [if_neg hv]; exact if_neg hv
  rw [Multiset.sum_bind]
  simp only [r]
  split_ifs <;> simp [tr]

omit hT

theorem inducedMeansImplication_holds : InducedMeansImplication := by
  intro mn dg K _ _ α β ha
  choose T hN hT using (dg K).fib
  have ba := (mn K).tm α ha
  refine ⟨fun c m => ?_, fun hb m => ?_, ?_⟩
  · rwa [trace_inductionToRat hT, hasDirichletMean_degreeOnePlaceSum_iff hT (dg K) ba] at m
  · have bb := (mn K).tm β hb
    have e : tr (inductionToRat α) - tr (inductionToRat β) = degreeOnePlaceSum T (tr α - tr β) := by
      funext w
      simp only [trace_inductionToRat hT, degreeOnePlaceSum, Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    obtain ⟨C, hC⟩ : Bd (tr α - tr β) := by
      obtain ⟨C, hC⟩ := ba
      obtain ⟨D, hD⟩ := bb
      exact ⟨C + D, fun v => (norm_sub_le _ _).trans (add_le_add (hC v) (hD v))⟩
    unfold Close HasMeanInnerProduct at m ⊢
    rw [e]
    generalize tr α - tr β = φ at m hC
    have b : ∀ v, ‖φ v * conj (φ v)‖ ≤ C ^ 2 := fun v => by
      rw [norm_mul, RCLike.norm_conj, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC v) 2
    have m' := (mn ℚ).mul _ _ (Module.finrank ℚ K : ℝ) ((hasDirichletMean_degreeOnePlaceSum_iff hT (dg K) ⟨_, b⟩ 0).2 m)
    have hN' : ∀ w, ((T w).card : ℝ) ≤ Module.finrank ℚ K := fun w => by exact_mod_cast hN w
    refine (mn ℚ).zero _ fun ε hε => ⟨_, _, ⟨Module.finrank ℚ K * (Module.finrank ℚ K * C ^ 2), fun w => ?_⟩, .of_forall fun w => ?_, m', by simpa using hε.le⟩
    · rw [norm_mul, Complex.norm_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C ^ 2) fun v _ => ?_).trans ?_)) (Nat.cast_nonneg _)
      · split_ifs
        exacts [b v, by rw [norm_zero]; positivity]
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hN' w) (sq_nonneg C)
    · rw [norm_mul, RCLike.norm_conj, ← sq, Complex.re_ofReal_mul]
      have r : (degreeOnePlaceSum T (fun v => φ v * conj (φ v)) w).re = ∑ v ∈ T w, ‖if HasResidueDegreeOne ℚ v then φ v else 0‖ ^ 2 := by
        rw [degreeOnePlaceSum, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · simp
      rw [r]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
      exact mul_le_mul_of_nonneg_right (hN' w) (Finset.sum_nonneg fun v _ => sq_nonneg _)
  · obtain ⟨n, h⟩ := ha
    filter_upwards [(dg K).down _ h] with w hw z hz
    rw [inductionToRat_eq_sum_nthRoots hT, Multiset.mem_sum] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 hz
    have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1
    have := (hw v ((hT w v).1 hv)).2 y hy
    rw [← (Polynomial.mem_nthRoots f0).1 hz, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne').1 this

end GeneralLinearForms.LanglandsGroupStatements
