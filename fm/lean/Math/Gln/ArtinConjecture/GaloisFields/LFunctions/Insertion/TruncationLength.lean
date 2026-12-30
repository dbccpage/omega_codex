import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.SeriesValue
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.FormalExponentialFacts

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

def HasMonomialGradedLength (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) : Prop :=
  ∀ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) → MvPowerSeries.coeff μ Φ ∈ W.Len i (len μ)

variable {W i} {c : Consts}

theorem len_zero : len (0 : B.P →₀ ℕ) = 1 := by simp [len]

theorem len_single (p : B.P) : len (Finsupp.single p 1) = nm p := by simp [len]

theorem one_mem_len (hA3 : W.A3 c) : (1 : W.Pt i → ℂ) ∈ W.Len i 1 := by
  refine Submodule.subset_span ⟨1, 1, le_rfl, le_rfl, by norm_num, 1, hA3.one i, 1, ?_, ?_⟩
  · refine Submodule.subset_span ⟨0, by simp, by simp [len_zero], ?_⟩
    funext g; simp [mono]
  · funext z; simp

theorem one_mem_len' (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c) (μ : B.P →₀ ℕ) :
    (1 : W.Pt i → ℂ) ∈ W.Len i (len μ) :=
  ((hPo B c W hP hA3).2 i).2.1 (by exact_mod_cast ((hM B.toPlaces hP).2.2.2.1 μ 0).2.1) (one_mem_len hA3)

theorem gr_mul (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c)
    {Φ Ψ : MvPowerSeries B.P (W.Pt i → ℂ)} (h1 : HasMonomialGradedLength W i Φ) (h2 : HasMonomialGradedLength W i Ψ) : HasMonomialGradedLength W i (Φ * Ψ) := by
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hs : ∀ ν : B.P →₀ ℕ, ν ≤ μ → ∀ p ∈ ν.support, pl p ∉ W.S := fun ν hν p hp =>
    hμ p (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp (by have := hν p; omega))
  have hm := ((((hPo B c W hP hA3).2 i).2.2.2.2.1 _ _ (h1 x.1 (hs _ (hx ▸ le_self_add) ))).2.2.2.2.2 _ _
    (h2 x.2 (hs _ (hx ▸ le_add_self)))).1
  rw [← hx, ((hM B.toPlaces hP).2.2.2.1 x.1 x.2).1]
  push_cast
  exact hm

theorem gr_one (hA3 : W.A3 c) : HasMonomialGradedLength W i 1 := by
  intro μ _
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · rw [h, len_zero]; exact_mod_cast one_mem_len hA3
  · exact zero_mem _

theorem gr_pow (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c)
    {Φ : MvPowerSeries B.P (W.Pt i → ℂ)} (h : HasMonomialGradedLength W i Φ) : ∀ n : ℕ, HasMonomialGradedLength W i (Φ ^ n)
  | 0 => by rw [pow_zero]; exact gr_one hA3
  | n + 1 => by rw [pow_succ]; exact gr_mul hM hP hPo hA3 (gr_pow hM hP hPo hA3 h n) h

theorem gr_res {Q : B.P → Prop} {Φ : MvPowerSeries B.P (W.Pt i → ℂ)} (h : HasMonomialGradedLength W i Φ) : HasMonomialGradedLength W i (res Q Φ) := by
  intro μ hμ
  show (if ∀ p ∈ μ.support, Q p then MvPowerSeries.coeff μ Φ else 0) ∈ _
  split_ifs
  · exact h μ hμ
  · exact zero_mem _

theorem gr_lin (Q : B.P → Prop) (l : B.P → W.Pt i → ℂ) (hl : ∀ p, Q p → pl p ∉ W.S → l p ∈ W.Len i (nm p)) :
    HasMonomialGradedLength W i (res Q (lin l)) := by
  intro μ hμ
  show (if ∀ p ∈ μ.support, Q p then (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0) else 0) ∈ _
  split_ifs with hq
  · refine Submodule.sum_mem _ fun p hp => ?_
    split_ifs with he
    · rw [he, len_single]; exact hl p (hq p hp) (hμ p hp)
    · exact zero_mem _
  · exact zero_mem _

theorem gr_quad (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c) (Q : B.P → Prop) :
    HasMonomialGradedLength W i (res Q quad) := by
  intro μ _
  show (if ∀ p ∈ μ.support, Q p then (∑ p ∈ μ.support,
    if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : W.Pt i → ℂ) else 0) else 0) ∈ _
  split_ifs
  · refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs
    · exact one_mem_len' hM hP hPo hA3 μ
    · exact zero_mem _
  · exact zero_mem _

theorem x_mem (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c) (p : B.P) (hp : pl p ∉ W.S) :
    (fun z : W.Pt i => W.x i p z.2) ∈ W.Len i (nm p) := by
  have hK : (fun g => W.x i p g) ∈ W.LenK i (nm p) := Submodule.subset_span
    ⟨Finsupp.single p 1, by simp [hp], by rw [len_single], by funext g; simp [mono]⟩
  exact (((hPo B c W hP hA3).2 i).2.2.2.1 _ _ hK).2.2.2.1

theorem gr_V (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c) : HasMonomialGradedLength W i (W.V i) := by
  intro μ hμ
  exact ((hPo B c W hP hA3).2 i).2.2.2.2.2.2 _ (fun p hp => x_mem hP hPo hA3 p hp) μ hμ

theorem gr_legSer (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c) (e₁ e₂ : ℝ) (r₁ r₂ k : ℕ)
    (hβ : ∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → β W c i e₂ p ∈ W.Len i (nm p)) :
    HasMonomialGradedLength W i (legSer W c i e₁ e₂ r₁ r₂ k) := by
  unfold legSer
  refine gr_mul hM hP hPo hA3 (gr_mul hM hP hPo hA3 (gr_mul hM hP hPo hA3 (gr_res (gr_V hP hPo hA3))
    (gr_pow hM hP hPo hA3 (gr_lin _ _ fun p _ hp => x_mem hP hPo hA3 p hp) _))
    (gr_pow hM hP hPo hA3 (gr_lin _ _ fun p hq hp => sub_mem (x_mem hP hPo hA3 p hp) (hβ p hq)) _))
    (gr_pow hM hP hPo hA3 (gr_quad hM hP hPo hA3 _) _)

theorem eta_ne {Y : ℝ} (hY : 0 < Y) {μ : B.P →₀ ℕ} (hlp : (0 : ℝ) < len μ)
    (h : η₀ (Real.log (len μ / Y)) ≠ 0) : (len μ : ℝ) < Real.exp 1 * Y := by
  by_contra h'
  apply h
  apply eta_zero
  rw [Real.le_log_iff_exp_le (div_pos hlp hY), le_div_iff₀ hY]
  linarith

theorem mono_ne {a : B.P → ℂ} {μ : B.P →₀ ℕ} (h : mono a μ ≠ 0) : ∀ p ∈ μ.support, a p ≠ 0 := by
  intro p hp ha
  apply h
  unfold mono Finsupp.prod
  exact Finset.prod_eq_zero hp (by simp [ha, zero_pow (Finsupp.mem_support_iff.mp hp)])

theorem cut_mem (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hPo : ArtinGalois.MeanValueSeriesProperties.Poly) (hA3 : W.A3 c)
    {Φ : MvPowerSeries B.P (W.Pt i → ℂ)} (hΦ : HasMonomialGradedLength W i Φ) {a : B.P → ℂ} (ha : ∀ p, pl p ∈ W.S → a p = 0)
    {Y L : ℝ} (hY : 0 < Y) (hL : Real.exp 1 * Y ≤ L) : cut Φ a Y ∈ W.Len i L := by
  have ht : ∀ μ : B.P →₀ ℕ, ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ Φ ∈ W.Len i L := by
    intro μ
    by_cases h0 : (η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ = 0
    · rw [h0, zero_smul]; exact zero_mem _
    refine Submodule.smul_mem _ _ ?_
    have hlp : (0 : ℝ) < len μ := Nat.cast_pos.mpr ((hM B.toPlaces hP).2.2.2.1 μ 0).2.1
    have h1 := eta_ne hY hlp (fun h => h0 (by rw [h, ofReal_zero, zero_mul]))
    have h2 := mono_ne (fun h => h0 (by rw [h, mul_zero]))
    exact ((hPo B c W hP hA3).2 i).2.1 (h1.le.trans hL)
      (hΦ μ fun p hp hS => h2 p hp (ha p hS))
  unfold cut
  rw [finsum_def]
  split_ifs
  · exact Submodule.sum_mem _ fun μ _ => ht μ
  · exact zero_mem _

theorem cut_part (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) {X : Type} (Φ : MvPowerSeries B.P (X → ℂ)) (a : B.P → ℂ)
    {Y H : ℝ} (hY : 0 < Y) (hH : Real.exp 1 * Y ≤ H) : cut Φ a Y = cut Φ (part 0 H a) Y := by
  unfold cut
  congr 1
  funext μ
  congr 1
  by_cases h0 : η₀ (Real.log (len μ / Y)) = 0
  · rw [h0, ofReal_zero, zero_mul, zero_mul]
  have hlp : (0 : ℝ) < len μ := Nat.cast_pos.mpr ((hM B.toPlaces hP).2.2.2.1 μ 0).2.1
  have h1 := eta_ne hY hlp h0
  congr 1
  refine Finsupp.prod_congr fun p hp => ?_
  have h2 : (nm p : ℝ) ≤ len μ := by exact_mod_cast ArtinGaloisProofs.MeanCoefficientwiseIntegral.placeNorm_le_length_of_mono hM hP hp
  have h3 : (0 : ℝ) < nm p := by
    have := ((hM B.toPlaces hP).1 p).2.2.2
    exact_mod_cast (by omega : 0 < nm p)
  simp only [part]
  rw [if_pos ⟨h3, by linarith⟩]

end ArtinGaloisProofs.LegCutIntegral
