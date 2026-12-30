import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.PolynomialEvaluation
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DenominatorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.A6
variable {B : Base}
set_option maxHeartbeats 800000

def wc (Y : ℝ) (x : (B.P →₀ ℕ) × (B.P →₀ ℕ)) : ℂ :=
  (cE Y x.1 : ℂ) * (cE Y x.2 : ℂ) * (mono (fun _ => (-1 : ℂ)) x.1 / (fact x.1 : ℂ) * (1 / (fact x.2 : ℂ)))

lemma norm_sum_antidiagonal_weight_le (hx : MeanValueSeriesProperties.FormalExponentialProperties) (Y : ℝ) (m : B.P →₀ ℕ) (s : Finset ((B.P →₀ ℕ) × (B.P →₀ ℕ)))
    (hs : s ⊆ Finset.HasAntidiagonal.antidiagonal m) :
    ‖∑ x ∈ s, wc Y x‖ ≤ ‖mono (fun _ => (2 : ℂ)) m‖ / fact m := by
  let u : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℝ := fun x => 1 / (fact x.1 : ℝ) * (1 / (fact x.2 : ℝ))
  have hu : ∀ x, 0 ≤ u x := fun x => by simp only [u]; positivity
  have h := sum_antidiagonal_mono_div_fact hx (fun _ : B.P => (1 : ℂ)) (fun _ => 1) m
  rw [show ((fun _ => (1 : ℂ)) + fun _ => (1 : ℂ) : B.P → ℂ) = fun _ => 2 from by funext; norm_num] at h
  have hc : ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, u x : ℝ) : ℂ) =
      mono (fun _ => (2 : ℂ)) m / (fact m : ℂ) := by
    rw [← h]; push_cast [u]; simp [mono]
  have h2 := congrArg norm hc
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun x _ => hu x), norm_div,
    Complex.norm_natCast] at h2
  rw [← h2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := u) fun x _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hu x))
  have n1 : ‖mono (fun _ => (-1 : ℂ)) x.1‖ = 1 := by simp [mono_norm, Finsupp.prod]
  simp only [wc, u, norm_mul, norm_div, norm_one, n1, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cE_nonneg_and_le_one _ _).1]
  exact mul_le_of_le_one_left (by positivity) (mul_le_one₀ (cE_nonneg_and_le_one _ _).2 (cE_nonneg_and_le_one _ _).1 (cE_nonneg_and_le_one _ _).2)

lemma exists_mollifier_defect_series (hm : MeanValueSeriesProperties.Mono) (hx : MeanValueSeriesProperties.FormalExponentialProperties) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ g : (B.P →₀ ℕ) →₀ ℂ, (∀ μ ∈ g.support, Y ≤ len μ ∧ (len μ : ℝ) ≤ 9 * Y ^ 2) ∧
      gsq g ≤ Real.exp (4 * ∑ p ∈ ((hm B.toPlaces hB).2.1 (9 * Y ^ 2)).1.toFinset, ‖a p‖ ^ 2) ∧
      ∀ a₁, ev g a₁ = 1 - lengthTruncatedExponential (-pw a a₁) Y * lengthTruncatedExponential (pw a a₁) Y := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨-, hfin, -, hadd, -, -, -, hexp⟩ := hm B.toPlaces hB
  let S := (hfin (3 * Y)).2.toFinset
  have hSm : ∀ μ : B.P →₀ ℕ, μ ∈ S ↔ (len μ : ℝ) ≤ 3 * Y := fun μ => Set.Finite.mem_toFinset _
  let ns : (B.P →₀ ℕ) → ℂ := mono fun _ => (-1 : ℂ)
  let w : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℂ := wc Y
  let d : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℂ := fun x =>
    w x * (mono a (x.1 + x.2) * (Real.sqrt (fact (x.1 + x.2)) : ℂ))
  let g : (B.P →₀ ℕ) →₀ ℂ :=
    Finsupp.single 0 1 - ∑ x ∈ S ×ˢ S, Finsupp.single (mapDomainBar (x.1 + x.2)) (d x)
  have hev : ∀ a₁, ev g a₁ = 1 - lengthTruncatedExponential (-pw a a₁) Y * lengthTruncatedExponential (pw a a₁) Y := by
    intro a₁
    rw [ev_eq, cutE_eq_sum _ hY0 S (fun μ h => (hSm μ).2 h), cutE_eq_sum _ hY0 S (fun μ h => (hSm μ).2 h),
      Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [g, map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    congr 1
    · simp [mono, fact]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hneg : mono (-pw a a₁) x.1 = ns x.1 * mono (pw a a₁) x.1 := by
      rw [← mono_mul]; congr 1; funext p; simp
    have hpw : mono (pw a a₁) x.1 * mono (pw a a₁) x.2 =
        mono a (x.1 + x.2) * mono a₁ (mapDomainBar (x.1 + x.2)) := by
      rw [← (hadd x.1 x.2).2.2, mono_bmap_eq_mono_comp_bar hm hB, ← mono_mul]; rfl
    have hs : (Real.sqrt (fact (x.1 + x.2)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 (fact_pos _))).ne'
    rw [hneg, fact_bmap_eq hm hB]
    simp only [d, w, wc, ns]
    field_simp
    linear_combination -((cE Y x.1 : ℂ) * (cE Y x.2 : ℂ) * mono (fun _ => (-1 : ℂ)) x.1 * (fact x.1 : ℂ)⁻¹ * (fact x.2 : ℂ)⁻¹) * hpw
  have hgv : ∀ m, g (mapDomainBar m) = (if m = 0 then 1 else 0) -
      (mono a m * (Real.sqrt (fact m) : ℂ)) * ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 + x.2 = m), w x := by
    intro m
    simp only [g, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    congr 1
    · have : (0 = mapDomainBar m) ↔ m = 0 := by
        constructor
        · intro h; have := congrArg mapDomainBar h; rw [bmap_bmap_eq_self hm hB] at this; simpa [mapDomainBar] using this.symm
        · rintro rfl; simp [mapDomainBar]
      simp only [this]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxm : x.1 + x.2 = m
    · subst hxm; rw [if_pos rfl, if_pos rfl]; simp only [d]; ring
    · rw [if_neg hxm, if_neg fun h => hxm ?_]
      rw [← bmap_bmap_eq_self hm hB (x.1 + x.2), h, bmap_bmap_eq_self hm hB]
  clear_value g
  have hlow : ∀ m : B.P →₀ ℕ, (len m : ℝ) ≤ Y → g (mapDomainBar m) = 0 := by
    intro m hmY
    have hle : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m, (len x.1 : ℝ) ≤ Y ∧ (len x.2 : ℝ) ≤ Y := by
      intro x hx'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx'
      obtain ⟨h1, -, -⟩ := hadd x.1 x.2
      rw [hx'] at h1
      have p1 := (hadd x.1 x.2).2.1
      have p2 := (hadd x.2 x.1).2.1
      have q1 : len x.1 ≤ len m := by rw [h1]; exact Nat.le_mul_of_pos_right _ p2
      have q2 : len x.2 ≤ len m := by rw [h1]; exact Nat.le_mul_of_pos_left _ p1
      exact ⟨le_trans (by exact_mod_cast q1) hmY, le_trans (by exact_mod_cast q2) hmY⟩
    have hf : (S ×ˢ S).filter (fun x => x.1 + x.2 = m) = Finset.HasAntidiagonal.antidiagonal m := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product, hSm, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have := hle x (Finset.HasAntidiagonal.mem_antidiagonal.2 h)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, w x = mono (fun _ => (0 : ℂ)) m / (fact m : ℂ) := by
      rw [show (fun _ => (0 : ℂ)) = ((fun _ => (-1 : ℂ)) + fun _ => (1 : ℂ) : B.P → ℂ) from by funext; simp,
        ← sum_antidiagonal_mono_div_fact hx]
      refine Finset.sum_congr rfl fun x hx' => ?_
      simp only [w, wc, cE_eq_one_of_len_le hY0 (hle x hx').1, cE_eq_one_of_len_le hY0 (hle x hx').2]
      simp [ns, mono]
    rw [hgv, hf, hs]
    by_cases h0 : m = 0
    · subst h0; simp [mono, fact]
    · simp [h0, mono_zero h0]
  have hsupp : ∀ m : B.P →₀ ℕ, g (mapDomainBar m) ≠ 0 → Y < len m ∧ (len m : ℝ) ≤ 9 * Y ^ 2 := by
    intro m hne
    have h1 : Y < len m := lt_of_not_ge fun h => hne (hlow m h)
    refine ⟨h1, ?_⟩
    have h0 : m ≠ 0 := by rintro rfl; simp [len] at h1; linarith
    by_contra hc
    apply hne
    rw [hgv, if_neg h0, Finset.sum_eq_zero (fun x hx' => ?_)]
    · simp
    simp only [Finset.mem_filter, Finset.mem_product, hSm] at hx'
    obtain ⟨⟨h2, h3⟩, h4⟩ := hx'
    have := mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
    rw [← Nat.cast_mul, ← (hadd x.1 x.2).1, h4] at this
    exact absurd (by linarith) hc
  refine ⟨g, fun μ hμ => ?_, ?_, hev⟩
  · have := hsupp (mapDomainBar μ) (by rw [bmap_bmap_eq_self hm hB]; exact Finsupp.mem_support_iff.1 hμ)
    rw [len_bmap_eq hm hB] at this; exact ⟨this.1.le, this.2⟩
  · set F := (hfin (9 * Y ^ 2)).1.toFinset
    let l : B.P → ℂ := fun p => if p ∈ F then (2 * a p) ^ 2 else 0
    have hb : ∀ μ ∈ g.support, ‖g μ‖ ^ 2 ≤ ‖mono l (mapDomainBar μ)‖ / (fact (mapDomainBar μ) : ℝ) := by
      intro μ hμ
      have hne : g (mapDomainBar (mapDomainBar μ)) ≠ 0 := by rw [bmap_bmap_eq_self hm hB]; exact Finsupp.mem_support_iff.1 hμ
      rw [show g μ = g (mapDomainBar (mapDomainBar μ)) by rw [bmap_bmap_eq_self hm hB]]
      generalize mapDomainBar μ = m at hne ⊢
      obtain ⟨h1, h9⟩ := hsupp m hne
      have h0 : m ≠ 0 := by rintro rfl; simp [len] at h1; linarith
      rw [hgv, if_neg h0, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hl : mono l m = mono (fun _ => (2 : ℂ)) m ^ 2 * mono a m ^ 2 := by
        rw [← mul_pow, ← mono_mul, pow_two, ← mono_mul]
        refine Finsupp.prod_congr fun p hp => ?_
        have : p ∈ F := by
          rw [Set.Finite.mem_toFinset]
          exact le_trans (by exact_mod_cast placeNorm_le_length hm hB hp) h9
        simp [l, this, pow_two]
      have hw : ‖∑ x ∈ (S ×ˢ S).filter (fun x => x.1 + x.2 = m), w x‖ ≤ ‖mono (fun _ => (2 : ℂ)) m‖ / fact m :=
        norm_sum_antidiagonal_weight_le hx Y m _ fun x hx' => Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hx').2
      have hf0 : (0 : ℝ) < fact m := Nat.cast_pos.2 (fact_pos m)
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by positivity)) 2).trans (le_of_eq ?_)
      rw [hl, norm_mul, norm_pow, norm_pow]
      field_simp
      rw [Real.sq_sqrt hf0.le]
      ring
    have hls : Summable fun p => ‖l p‖ := summable_of_ne_finset_zero (s := F) fun p hp => by simp [l, hp]
    calc gsq g ≤ ∑ μ ∈ g.support, ‖mono l (mapDomainBar μ)‖ / (fact (mapDomainBar μ) : ℝ) := Finset.sum_le_sum hb
      _ = ∑ m ∈ g.support.image mapDomainBar, ‖mono l m‖ / (fact m : ℝ) :=
          (Finset.sum_image (f := fun m => ‖mono l m‖ / (fact m : ℝ))
            (Function.LeftInverse.injective (g := mapDomainBar) (bmap_bmap_eq_self hm hB)).injOn).symm
      _ ≤ Real.exp (∑' p, ‖l p‖) := sum_le_hasSum _ (fun m _ => by positivity) (hexp l hls).2
      _ = _ := by
          rw [tsum_eq_sum (s := F) fun p hp => by simp [l, hp], Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun p hp => by simp [l, hp, norm_pow, mul_pow]; norm_num

end ArtinGaloisProofs.DenominatorFactorBound
