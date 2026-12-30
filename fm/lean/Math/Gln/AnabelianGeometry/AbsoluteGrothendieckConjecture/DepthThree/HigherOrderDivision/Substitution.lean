import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.HigherOrderDivision.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Main

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def polyFamilySubst {h : ℕ} (i : Fin h) (P : ℕ → Polynomial ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  fun L => ∑' n : ℕ, coeff (L.update i n) f * (P n).coeff (L i)

theorem polyFamilySubst_coeff {h : ℕ} (i : Fin h) (P : ℕ → Polynomial ℂ_[p])
    (f : MvPowerSeries (Fin h) ℂ_[p]) (L : Fin h →₀ ℕ) :
    coeff L (polyFamilySubst p i P f) = ∑' n : ℕ, coeff (L.update i n) f * (P n).coeff (L i) := rfl

def polyFamilyCoeffBound (ρ : ℝ) (P : ℕ → Polynomial ℂ_[p]) : Prop :=
  ∀ l, ∃ C : ℝ, ∀ n, ‖(P n).coeff l‖ ≤ C * ρ ^ n

theorem prod_pow_update_eq_pow_mul_prod_erase {h : ℕ} (ρ : ℝ) (i : Fin h) (L : Fin h →₀ ℕ) (n : ℕ) :
    ∏ m, ρ ^ (L.update i n) m = ρ ^ n * ∏ m ∈ Finset.univ.erase i, ρ ^ L m := by
  rw [prod_pow_eq_mul_prod_erase i]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun m hm => by
      simp [Finsupp.update_apply, (Finset.mem_erase.1 hm).1]

theorem update_inj {h : ℕ} (i : Fin h) (L : Fin h →₀ ℕ) :
    Function.Injective fun n : ℕ => L.update i n := fun a b hab => by
  have := DFunLike.congr_fun hab i
  simpa using this

theorem polyFamilyCoeffBound_of_norm_coeff_le {ρ B : ℝ} (hρ : 0 < ρ) {P : ℕ → Polynomial ℂ_[p]}
    (hB : ∀ n l, ‖(P n).coeff l‖ * ρ ^ l ≤ B * ρ ^ n) : polyFamilyCoeffBound p ρ P := by
  intro l
  refine ⟨B / ρ ^ l, fun n => ?_⟩
  have hl : 0 < ρ ^ l := pow_pos hρ l
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  exact hB n l

theorem polyFamilySubst_summable {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P : ℕ → Polynomial ℂ_[p]}
    (hP : polyFamilyCoeffBound p ρ P) {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ)
    (i : Fin h) (L : Fin h →₀ ℕ) :
    Summable fun n : ℕ => coeff (L.update i n) f * (P n).coeff (L i) := by
  obtain ⟨C, hC⟩ := hP (L i)
  set W := ∏ m ∈ Finset.univ.erase i, ρ ^ L m
  have hW : 0 < W := Finset.prod_pos fun _ _ => pow_pos hρ _
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := ((wt_tendsto p hf).comp
    (update_inj i L).tendsto_cofinite).const_mul (|C| / W)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  simp only [Function.comp_apply, prod_pow_update_eq_pow_mul_prod_erase]
  rw [norm_mul]
  have h1 : ‖(P n).coeff (L i)‖ ≤ |C| * ρ ^ n :=
    (hC n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hρ.le n))
  calc ‖coeff (L.update i n) f‖ * ‖(P n).coeff (L i)‖
      ≤ ‖coeff (L.update i n) f‖ * (|C| * ρ ^ n) := by gcongr
    _ = |C| / W * (‖coeff (L.update i n) f‖ * (ρ ^ n * W)) := by
        field_simp

theorem polyradiusGaussNorm_le_of_coeff_le {h : ℕ} {ρ K : ℝ} {g : MvPowerSeries (Fin h) ℂ_[p]} (hK : 0 ≤ K)
    (hg : ∀ L : Fin h →₀ ℕ, ‖coeff L g‖ * ∏ m, ρ ^ L m ≤ K) :
    polyradiusGaussNorm (fun _ => ρ) g ≤ K := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  exact Real.iSup_le (fun L => by rw [finsupp_prod_const_pow_eq_prod]; exact hg L) hK

theorem polyFamilySubst_le {h : ℕ} {ρ B : ℝ} (hρ : 0 < ρ) (hB0 : 0 ≤ B) {P : ℕ → Polynomial ℂ_[p]}
    (hB : ∀ n l, ‖(P n).coeff l‖ * ρ ^ l ≤ B * ρ ^ n) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (i : Fin h) (L : Fin h →₀ ℕ) :
    ‖coeff L (polyFamilySubst p i P f)‖ * ∏ m, ρ ^ L m ≤ B * polyradiusGaussNorm (fun _ => ρ) f := by
  have hG : 0 ≤ polyradiusGaussNorm (fun _ => ρ) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
  set W := ∏ m ∈ Finset.univ.erase i, ρ ^ L m
  have hW : 0 < W := Finset.prod_pos fun _ _ => pow_pos hρ _
  have hwL : ∏ m, ρ ^ L m = ρ ^ L i * W := prod_pow_eq_mul_prod_erase i _ ρ
  have hwL0 : 0 < ∏ m, ρ ^ L m := by rw [hwL]; exact mul_pos (pow_pos hρ _) hW
  have hterm : ∀ n, ‖coeff (L.update i n) f * (P n).coeff (L i)‖ ≤
      B * polyradiusGaussNorm (fun _ => ρ) f / ∏ m, ρ ^ L m := by
    intro n
    rw [le_div_iff₀ hwL0, norm_mul, hwL]
    calc ‖coeff (L.update i n) f‖ * ‖(P n).coeff (L i)‖ * (ρ ^ L i * W)
        = ‖coeff (L.update i n) f‖ * (‖(P n).coeff (L i)‖ * ρ ^ L i) * W := by ring
      _ ≤ ‖coeff (L.update i n) f‖ * (B * ρ ^ n) * W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n (L i)) (norm_nonneg _)) hW.le
      _ = B * (‖coeff (L.update i n) f‖ * ∏ m, ρ ^ (L.update i n) m) := by
          rw [prod_pow_update_eq_pow_mul_prod_erase]; ring
      _ ≤ B * polyradiusGaussNorm (fun _ => ρ) f := by gcongr; exact norm_coeff_mul_prod_le_gaussNorm p hf _
  have ht := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) hterm
  rw [polyFamilySubst_coeff]
  calc ‖∑' n : ℕ, coeff (L.update i n) f * (P n).coeff (L i)‖ * ∏ m, ρ ^ L m
      ≤ B * polyradiusGaussNorm (fun _ => ρ) f / (∏ m, ρ ^ L m) * ∏ m, ρ ^ L m :=
        mul_le_mul_of_nonneg_right ht hwL0.le
    _ = B * polyradiusGaussNorm (fun _ => ρ) f := div_mul_cancel₀ _ hwL0.ne'

theorem polyFamilySubst_gauss {h : ℕ} {ρ B : ℝ} (hρ : 0 < ρ) (hB0 : 0 ≤ B) {P : ℕ → Polynomial ℂ_[p]}
    (hB : ∀ n l, ‖(P n).coeff l‖ * ρ ^ l ≤ B * ρ ^ n) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (i : Fin h) :
    polyradiusGaussNorm (fun _ => ρ) (polyFamilySubst p i P f) ≤ B * polyradiusGaussNorm (fun _ => ρ) f :=
  polyradiusGaussNorm_le_of_coeff_le p (mul_nonneg hB0 (MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _))
    (polyFamilySubst_le p hρ hB0 hB hf i)

theorem polyFamilySubst_mem {h : ℕ} {ρ B : ℝ} (hρ : 0 < ρ) (hB0 : 0 ≤ B) {P : ℕ → Polynomial ℂ_[p]}
    (hB : ∀ n l, ‖(P n).coeff l‖ * ρ ^ l ≤ B * ρ ^ n) (hdeg : ∀ n l, n < l → (P n).coeff l = 0)
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (i : Fin h) :
    polyFamilySubst p i P f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ := by
  show IsRestricted _ _
  unfold IsRestricted
  simp only [finsupp_prod_const_pow_eq_prod]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  set δ := ε / (B + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hF : {M : Fin h →₀ ℕ | ¬ (‖coeff M f‖ * ∏ m, ρ ^ M m < δ)}.Finite := by
    have := (Metric.tendsto_nhds.1 (wt_tendsto p hf)) δ hδ
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun M hM => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hM ⊢
    rwa [abs_of_nonneg (by positivity)]
  refine (hF.biUnion fun M _ => (Set.finite_Iic (M i)).image fun l => M.update i l).subset ?_
  intro L hL
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hL
  rw [abs_of_nonneg (by positivity)] at hL
  by_contra hcon
  apply hL
  set W := ∏ m ∈ Finset.univ.erase i, ρ ^ L m
  have hW : 0 < W := Finset.prod_pos fun _ _ => pow_pos hρ _
  have hwL : ∏ m, ρ ^ L m = ρ ^ L i * W := prod_pow_eq_mul_prod_erase i _ ρ
  have hwL0 : 0 < ∏ m, ρ ^ L m := by rw [hwL]; exact mul_pos (pow_pos hρ _) hW
  have hterm : ∀ n, ‖coeff (L.update i n) f * (P n).coeff (L i)‖ ≤ B * δ / ∏ m, ρ ^ L m := by
    intro n
    rw [le_div_iff₀ hwL0, norm_mul]
    by_cases hn : n < L i
    · rw [hdeg n (L i) hn]; simp only [norm_zero, mul_zero, zero_mul]; positivity
    · push Not at hn
      have hM : ‖coeff (L.update i n) f‖ * ∏ m, ρ ^ (L.update i n) m < δ := by
        by_contra hM
        apply hcon
        refine Set.mem_biUnion (x := L.update i n) hM ⟨L i, ?_, ?_⟩
        · show L i ≤ (L.update i n) i
          simpa using hn
        · show (L.update i n).update i (L i) = L
          rw [Finsupp.update_idem, Finsupp.update_self]
      rw [hwL]
      calc ‖coeff (L.update i n) f‖ * ‖(P n).coeff (L i)‖ * (ρ ^ L i * W)
          = ‖coeff (L.update i n) f‖ * (‖(P n).coeff (L i)‖ * ρ ^ L i) * W := by ring
        _ ≤ ‖coeff (L.update i n) f‖ * (B * ρ ^ n) * W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n (L i)) (norm_nonneg _)) hW.le
        _ = B * (‖coeff (L.update i n) f‖ * ∏ m, ρ ^ (L.update i n) m) := by
            rw [prod_pow_update_eq_pow_mul_prod_erase]; ring
        _ ≤ B * δ := by gcongr
  have ht := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) hterm
  rw [polyFamilySubst_coeff]
  calc ‖∑' n : ℕ, coeff (L.update i n) f * (P n).coeff (L i)‖ * ∏ m, ρ ^ L m
      ≤ B * δ / (∏ m, ρ ^ L m) * ∏ m, ρ ^ L m := mul_le_mul_of_nonneg_right ht hwL0.le
    _ = B * δ := div_mul_cancel₀ _ hwL0.ne'
    _ < ε := by
        rw [hδdef, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

theorem polyFamilySubst_id {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    polyFamilySubst p i (fun n => Polynomial.X ^ n) f = f := by
  ext L
  rw [polyFamilySubst_coeff, tsum_eq_single (L i) fun n hn => by
    rw [Polynomial.coeff_X_pow, if_neg (Ne.symm hn), mul_zero]]
  rw [Polynomial.coeff_X_pow, if_pos rfl, mul_one, Finsupp.update_self]

theorem polyFamilySubst_add {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P P' : ℕ → Polynomial ℂ_[p]}
    (hP : polyFamilyCoeffBound p ρ P) (hP' : polyFamilyCoeffBound p ρ P') {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (i : Fin h) :
    polyFamilySubst p i (fun n => P n + P' n) f = polyFamilySubst p i P f + polyFamilySubst p i P' f := by
  ext L
  rw [map_add, polyFamilySubst_coeff, polyFamilySubst_coeff, polyFamilySubst_coeff]
  simp only [Polynomial.coeff_add, mul_add]
  exact (polyFamilySubst_summable p hρ hP hf i L).tsum_add (polyFamilySubst_summable p hρ hP' hf i L)

theorem polyFamilySubst_sum {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} (s : Finset ι)
    (P : ι → ℕ → Polynomial ℂ_[p]) (hP : ∀ t ∈ s, polyFamilyCoeffBound p ρ (P t))
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (i : Fin h) :
    polyFamilySubst p i (fun n => ∑ t ∈ s, P t n) f = ∑ t ∈ s, polyFamilySubst p i (P t) f := by
  ext L
  rw [map_sum, polyFamilySubst_coeff]
  simp only [Polynomial.finsetSum_coeff, Finset.mul_sum, polyFamilySubst_coeff]
  exact Summable.tsum_finsetSum fun t ht => polyFamilySubst_summable p hρ (hP t ht) hf i L

theorem C_mul_X_pow_eq_monomial_single {h : ℕ} (i : Fin h) (c : ℂ_[p]) (l : ℕ) :
    (C c : MvPowerSeries (Fin h) ℂ_[p]) * X i ^ l = monomial (Finsupp.single i l) c := by
  ext n
  rw [coeff_C_mul, coeff_X_pow, coeff_monomial]
  split_ifs <;> simp

theorem coeff_C_mul_X_pow_mul {h : ℕ} (i : Fin h) (c : ℂ_[p]) (l : ℕ) (φ : MvPowerSeries (Fin h) ℂ_[p])
    (L : Fin h →₀ ℕ) :
    coeff L (C c * X i ^ l * φ) =
      if l ≤ L i then c * coeff (L - Finsupp.single i l) φ else 0 := by
  rw [C_mul_X_pow_eq_monomial_single, coeff_monomial_mul]
  simp only [Finsupp.single_le_iff]

theorem polyFamilySubst_C_mul_X_pow_mul {h : ℕ} (i : Fin h) (c : ℂ_[p]) (l : ℕ) (P : ℕ → Polynomial ℂ_[p])
    (f : MvPowerSeries (Fin h) ℂ_[p]) :
    polyFamilySubst p i (fun n => Polynomial.C c * Polynomial.X ^ l * P n) f =
      C c * X i ^ l * polyFamilySubst p i P f := by
  ext L
  rw [coeff_C_mul_X_pow_mul, polyFamilySubst_coeff]
  simp only [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with hl
  · rw [polyFamilySubst_coeff, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h1 : (L - Finsupp.single i l).update i n = L.update i n := by
      ext m
      rcases eq_or_ne m i with rfl | hm
      · simp
      · simp [Finsupp.update_apply, hm]
    have h2 : (L - Finsupp.single i l) i = L i - l := by simp
    rw [h1, h2]
    ring
  · simp

theorem polyFamilyCoeffBound_C_mul_X_pow_mul {ρ : ℝ} {P : ℕ → Polynomial ℂ_[p]} (hP : polyFamilyCoeffBound p ρ P) (c : ℂ_[p])
    (l : ℕ) : polyFamilyCoeffBound p ρ (fun n => Polynomial.C c * Polynomial.X ^ l * P n) := by
  intro m
  by_cases hl : l ≤ m
  · obtain ⟨K, hK⟩ := hP (m - l)
    refine ⟨‖c‖ * K, fun n => ?_⟩
    simp only [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hl,
      norm_mul]
    exact mul_le_mul_of_nonneg_left (hK n) (norm_nonneg _)
  · exact ⟨0, fun n => by simp [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hl]⟩

def polyInVariable {h : ℕ} (i : Fin h) (A : Polynomial ℂ_[p]) : MvPowerSeries (Fin h) ℂ_[p] :=
  Polynomial.aeval (X i) A

theorem polyFamilySubst_mulPoly {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P : ℕ → Polynomial ℂ_[p]}
    (hP : polyFamilyCoeffBound p ρ P) {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ)
    (i : Fin h) (A : Polynomial ℂ_[p]) :
    polyFamilySubst p i (fun n => A * P n) f = polyInVariable p i A * polyFamilySubst p i P f := by
  have hA : ∀ n, A * P n = ∑ l ∈ Finset.range (A.natDegree + 1),
      Polynomial.C (A.coeff l) * Polynomial.X ^ l * P n := by
    intro n
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul]
  simp only [hA]
  rw [polyFamilySubst_sum p hρ _ (fun l n => Polynomial.C (A.coeff l) * Polynomial.X ^ l * P n)
    (fun l _ => polyFamilyCoeffBound_C_mul_X_pow_mul p hP _ _) hf i]
  simp only [polyFamilySubst_C_mul_X_pow_mul]
  rw [polyInVariable, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_C_mul]

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision
