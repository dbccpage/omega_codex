import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open ArtinGalois.AW ArtinGalois.AW.Places

def jOf {B : Places} (μ : B.P →₀ ℕ) : ℕ := Nat.clog 2 (len μ)

theorem len_le_jOf {B : Places} (μ : B.P →₀ ℕ) : (len μ : ℝ) ≤ (2 : ℝ) ^ jOf μ := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (len μ)
  exact_mod_cast this

theorem jOf_lt {B : Places} (μ : B.P →₀ ℕ) (h1 : 1 ≤ len μ) : (2 : ℝ) ^ jOf μ < 2 * len μ := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [jOf, ← h]; simp
  · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hj : 1 ≤ Nat.clog 2 (len μ) := Nat.clog_pos (by norm_num) h
    have e : (2 : ℕ) ^ Nat.clog 2 (len μ) = 2 * 2 ^ (Nat.clog 2 (len μ)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hj).symm
    have : (2 : ℕ) ^ Nat.clog 2 (len μ) < 2 * len μ := by rw [e]; omega
    unfold jOf; exact_mod_cast this

theorem geom_tail (κ Y₀ : ℝ) (hκ : 0 < κ) (hY₀ : 0 < Y₀) (S : Finset ℕ) (hS : ∀ j ∈ S, Y₀ < (2 : ℝ) ^ j) :
    ∑ j ∈ S, ((2 : ℝ) ^ j) ^ (-κ) ≤ Y₀ ^ (-κ) / (1 - (2 : ℝ) ^ (-κ)) := by
  set r : ℝ := (2 : ℝ) ^ (-κ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-κ) = r ^ j := by
    intro j
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      mul_comm]
  simp only [hpow]
  have hden : 0 < 1 - r := by linarith
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simp only [Finset.sum_empty]; positivity
  set j₀ := S.min' h
  have hj₀ : ∀ j ∈ S, j₀ ≤ j := fun j hj => S.min'_le j hj
  have e : ∑ j ∈ S, r ^ j = r ^ j₀ * ∑ j ∈ S, r ^ (j - j₀) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [← pow_add]; congr 1; have := hj₀ j hj; omega
  have hinj : Set.InjOn (fun j => j - j₀) S := by
    intro a ha b hb hab; have := hj₀ a ha; have := hj₀ b hb; simp only at hab; omega
  have e2 : ∑ j ∈ S, r ^ (j - j₀) = ∑ i ∈ S.image (fun j => j - j₀), r ^ i := (Finset.sum_image hinj).symm
  have hgeo := hasSum_geometric_of_lt_one hr0.le hr1
  have hle : ∑ i ∈ S.image (fun j => j - j₀), r ^ i ≤ (1 - r)⁻¹ :=
    sum_le_hasSum _ (fun i _ => pow_nonneg hr0.le i) hgeo
  have hj0 : r ^ j₀ ≤ Y₀ ^ (-κ) := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hY₀ (hS j₀ (S.min'_mem h)).le (by linarith)
  rw [e, e2, div_eq_mul_inv]
  exact mul_le_mul hj0 hle (Finset.sum_nonneg fun i _ => pow_nonneg hr0.le i)
    (Real.rpow_nonneg hY₀.le _)

theorem dyadic {α : Type*} (jf : α → ℕ) (φ : α → ℂ) (C κ Y₀ : ℝ) (hκ : 0 < κ) (hY₀ : 0 < Y₀) (hC : 0 ≤ C)
    (h : ∀ (j : ℕ) (F : Finset α), (∀ μ ∈ F, jf μ = j) → ‖∑ μ ∈ F, φ μ‖ ≤ C * ((2 : ℝ) ^ j) ^ (-κ))
    (F : Finset α) (hF : ∀ μ ∈ F, Y₀ < (2 : ℝ) ^ jf μ) :
    ‖∑ μ ∈ F, φ μ‖ ≤ C * (Y₀ ^ (-κ) / (1 - (2 : ℝ) ^ (-κ))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := jf) (t := F.image jf) (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => h j _ fun μ hμ => (Finset.mem_filter.mp hμ).2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (geom_tail κ Y₀ hκ hY₀ _ ?_) hC
  intro j hj; obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hj; exact hF μ hμ


theorem primeNorm_pos_of_ax {B : Places} (hB : B.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p := by
  have := ((ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B hB).1 p).2.2.2; omega

theorem len_pos {B : Places} (hB : B.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : 1 ≤ len μ :=
  ((ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B hB).2.2.2.1 μ 0).2.1

theorem sh_sh_neg {B : Places} (hB : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (s : ℝ) : sh (sh a (-(s : ℂ))) (s : ℂ) = a := by
  funext p; simp only [sh]
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (primeNorm_pos_of_ax hB p).ne'
  rw [mul_assoc, ← Complex.cpow_add _ _ h0, neg_neg, add_neg_cancel, Complex.cpow_zero, mul_one]

theorem norm_sh {B : Places} (hB : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh, norm_mul]; rw [Complex.norm_natCast_cpow_of_pos (primeNorm_pos_of_ax hB p)]; simp

theorem triv_block (B : Places) (hB : B.HasBoundedNormMultiplicity) (M s ε : ℝ) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ (l a : B.P → ℂ) (j : ℕ) (F : Finset (B.P →₀ ℕ)), (∀ p, ‖l p‖ ≤ M) →
      (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) → (∀ μ ∈ F, jOf μ = j) →
      ∑ μ ∈ F, ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ K * ((2 : ℝ) ^ j) ^ (-(s - 1 - ε)) := by
  obtain ⟨K₀, hK₀⟩ := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.2.2.1 B hB M 0 ε le_rfl hε
  refine ⟨(2 : ℝ) ^ s * max K₀ 0, by positivity, fun l a j F hl ha hF => ?_⟩
  have hMo := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B hB
  set a' := sh a (-(s : ℂ))
  have ha' : ∀ p, ‖l p‖ ≤ M ∧ ‖a' p‖ ≤ M * (nm p : ℝ) ^ (0 : ℝ) := by
    intro p; refine ⟨hl p, ?_⟩
    rw [norm_sh hB, Real.rpow_zero, mul_one]
    have hn : (0 : ℝ) < nm p := by exact_mod_cast primeNorm_pos_of_ax hB p
    calc _ ≤ M * (nm p : ℝ) ^ (-s) * (nm p : ℝ) ^ s := by
          rw [Complex.neg_re, Complex.ofReal_re, neg_neg]
          exact mul_le_mul_of_nonneg_right (ha p) (Real.rpow_nonneg hn.le _)
      _ = M := by rw [mul_assoc, ← Real.rpow_add hn]; simp
  have hY : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hlen : ∀ μ ∈ F, (len μ : ℝ) ≤ (2 : ℝ) ^ j := fun μ hμ => hF μ hμ ▸ len_le_jOf μ
  have hT := (hK₀ l a' ((2 : ℝ) ^ j) F hY ha' hlen).1
  have e : ∀ μ ∈ F, ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤
      (2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ (-s) * ‖mono a' μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ := by
    intro μ hμ
    have e1 : mono a μ = mono a' μ * (len μ : ℂ) ^ (-(s : ℂ)) := by
      conv_lhs => rw [← sh_sh_neg hB a s]
      exact (hMo.2.2.2.2.1 μ a' (s : ℂ))
    rw [e1, mul_comm (mono a' μ), mul_assoc, norm_mul,
      Complex.norm_natCast_cpow_of_pos (by have := len_pos hB μ; omega)]
    simp only [Complex.neg_re, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := jOf_lt μ (len_pos hB μ)
    rw [hF μ hμ] at h1
    have hl0 : (0 : ℝ) < len μ := by exact_mod_cast (len_pos hB μ)
    have h2 : (2 : ℝ) ^ j / 2 ≤ len μ := by linarith
    calc (len μ : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ j / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ (-s) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.mul_sum]
  calc (2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ (-s) * ∑ μ ∈ F, ‖mono a' μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖
      ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ (-s) * (max K₀ 0 * ((2 : ℝ) ^ j) ^ (1 + 0 + ε)) :=
        mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          (by positivity)
    _ = (2 : ℝ) ^ s * max K₀ 0 * ((2 : ℝ) ^ j) ^ (-(s - 1 - ε)) := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h3 : ((2 : ℝ) ^ j) ^ (-s) * ((2 : ℝ) ^ j) ^ (1 + 0 + ε) = ((2 : ℝ) ^ j) ^ (-(s - 1 - ε)) := by
          rw [← Real.rpow_add h2]; congr 1; ring
        linear_combination ((2 : ℝ) ^ s * max K₀ 0) * h3

theorem sum_bound (B : Places) (hB : B.HasBoundedNormMultiplicity) (M s ε : ℝ) (hε : 0 < ε) (hs : 1 + ε < s) :
    ∃ K, 0 ≤ K ∧ ∀ (l a : B.P → ℂ), (∀ p, ‖l p‖ ≤ M) → (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) →
      ∀ (Y₀ : ℝ), 0 < Y₀ → ∀ F : Finset (B.P →₀ ℕ), (∀ μ ∈ F, Y₀ < len μ) →
      ∑ μ ∈ F, ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ K * Y₀ ^ (-(s - 1 - ε)) := by
  obtain ⟨K, hK0, hK⟩ := triv_block B hB M s ε (by linarith) hε
  have hκ : 0 < s - 1 - ε := by linarith
  refine ⟨K / (1 - (2 : ℝ) ^ (-(s - 1 - ε))), ?_, fun l a hl ha Y₀ hY₀ F hF => ?_⟩
  · have : (2 : ℝ) ^ (-(s - 1 - ε)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg hK0 (by linarith)
  have hd := dyadic jOf (fun μ => ((‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ : ℝ) : ℂ)) K (s - 1 - ε) Y₀ hκ hY₀ hK0
    (fun j F' hF' => by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact hK l a j F' hl ha hF') F (fun μ hμ => (hF μ hμ).trans_le (len_le_jOf μ))
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hd
  calc _ ≤ _ := hd
    _ = _ := by ring

theorem summable_primeNorm_rpow_neg_of_one_lt {B : Places} (hB : B.HasBoundedNormMultiplicity) (x : ℝ) (hx : 1 < x) : Summable fun p : B.P => (nm p : ℝ) ^ (-x) :=
  (ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B hB).2.2.1 x hx

theorem primeNorm_conjugate_of_ax {B : Places} (hB : B.HasBoundedNormMultiplicity) (p : B.P) : nm (bar p) = nm p :=
  ((ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B hB).1 p).2.1

def truncF {B : Places} (F : Finset B.P) (a : B.P → ℂ) : B.P → ℂ := fun p => if p ∈ F then a p else 0

theorem hasSum_quadraticExpSeries_exp (B : Places) (hB : B.HasBoundedNormMultiplicity) (M s : ℝ) (hs : 2 ≤ s) (l a : B.P → ℂ) (hl : ∀ p, ‖l p‖ ≤ M)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) :
    Summable (fun μ : B.P →₀ ℕ => ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖) ∧
    HasSum (fun μ : B.P →₀ ℕ => mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)) (exp (∑' p, a p * l p - pr a a / 2)) := by
  obtain ⟨K, hK0, hK⟩ := sum_bound B hB M s (1 / 2) (by norm_num) (by linarith)
  have hsum : Summable (fun μ : B.P →₀ ℕ => ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖) := by
    refine summable_of_sum_le (fun _ => norm_nonneg _) (fun F => hK l a hl ha (1 / 2) (by norm_num) F ?_)
    intro μ _; have := len_pos hB μ; have : (1 : ℝ) ≤ len μ := by exact_mod_cast this
    linarith
  refine ⟨hsum, ?_⟩
  let aF : Finset B.P → B.P → ℂ := fun F => truncF F a
  have hmono : ∀ F μ, mono (aF F) μ = if (μ.support ⊆ F) then mono a μ else 0 := by
    intro F μ; unfold mono Finsupp.prod
    split_ifs with h
    · exact Finset.prod_congr rfl fun p hp => by simp [aF, truncF, h hp]
    · obtain ⟨p, hp, hpF⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hp (by simp [aF, truncF, hpF, Finsupp.mem_support_iff.mp hp])
  have hE : ∀ F : Finset B.P, ∑' μ, (if μ.support ⊆ F then mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l) else 0) =
      exp (∑' p, aF F p * l p - pr (aF F) (aF F) / 2) := by
    intro F
    have hfin : (Function.support (aF F)).Finite :=
      F.finite_toSet.subset fun p hp => by
        by_contra h; exact hp (by simp only [aF, truncF]; rw [if_neg (by simpa using h)])
    have := (ArtinGalois.MeanValueTheory.basicEstimates_holds.2.1 B hB l (aF F) hfin).1.tsum_eq
    rw [← this]; congr 1; funext μ; rw [hmono]; split_ifs <;> simp
  have hL : Tendsto (fun F : Finset B.P => ∑' μ, (if μ.support ⊆ F then mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l) else 0)) atTop
      (𝓝 (∑' μ, mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun μ => ?_) (Filter.Eventually.of_forall fun F μ => ?_)
    · exact tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop μ.support).mono fun F hF => (if_pos hF).symm)
    · split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
  have hbd : ∀ p, 0 ≤ M * (nm p : ℝ) ^ (-s) := fun p => (norm_nonneg _).trans (ha p)
  have hsn := summable_primeNorm_rpow_neg_of_one_lt hB s (by linarith)
  have hsal : Summable fun p => a p * l p := by
    refine Summable.of_norm_bounded ((hsn.mul_left M).mul_right M) fun p => ?_
    rw [norm_mul]; exact mul_le_mul (ha p) (hl p) (norm_nonneg _) (hbd p)
  have h1 : Tendsto (fun F : Finset B.P => ∑' p, aF F p * l p) atTop (𝓝 (∑' p, a p * l p)) := by
    have := hsal.hasSum; unfold HasSum at this; simp only [SummationFilter.unconditional_filter] at this
    refine this.congr fun F => ?_
    rw [tsum_eq_sum (s := F) (fun p hp => by simp [aF, truncF, hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [aF, truncF, hp]
  have h2 : Tendsto (fun F : Finset B.P => pr (aF F) (aF F)) atTop (𝓝 (pr a a)) := by
    unfold pr
    refine tendsto_tsum_of_dominated_convergence (f := fun F p => aF F p * aF F (bar p)) (g := fun p => a p * a (bar p))
      (bound := fun p => M * (nm p : ℝ) ^ (-s) * M)
      ((hsn.mul_left M).mul_right _) (fun p => ?_) (Filter.Eventually.of_forall fun F p => ?_)
    · refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop ({p, bar p} : Finset B.P)).mono fun F hF => ?_)
      have h1 : p ∈ F := hF (by simp)
      have h2 : bar p ∈ F := hF (by simp)
      simp only [aF, truncF, if_pos h1, if_pos h2]
    · rw [norm_mul]
      have e1 : ‖aF F p‖ ≤ M * (nm p : ℝ) ^ (-s) := by
        simp only [aF, truncF]; split_ifs
        · exact ha p
        · simpa using hbd p
      have hn1 : (nm p : ℝ) ^ (-s) ≤ 1 := by
        have : (1 : ℝ) ≤ nm p := by exact_mod_cast primeNorm_pos_of_ax hB p
        exact Real.rpow_le_one_of_one_le_of_nonpos this (by linarith)
      have hnp : 0 < (nm p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by exact_mod_cast primeNorm_pos_of_ax hB p) _
      have hM : 0 ≤ M := by
        by_contra h; have h' := not_le.mp h; have := hbd p; nlinarith
      have e2 : ‖aF F (bar p)‖ ≤ M := by
        simp only [aF, truncF]; split_ifs
        · have := ha (bar p); rw [primeNorm_conjugate_of_ax hB] at this
          exact this.trans (by nlinarith)
        · simpa using hM
      exact mul_le_mul e1 e2 (norm_nonneg _) (hbd p)
  have hR := ((h1.sub (h2.div_const 2)).cexp)
  have heq := tendsto_nhds_unique (hL.congr fun F => hE F) hR
  rw [← heq]
  exact (Summable.of_norm hsum).hasSum

end ArtinGaloisProofs.SpectralSideMean
