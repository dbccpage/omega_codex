import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Slices

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

def seriesMulFirstVarPow (k : ℕ) (u : MvPowerSeries (Fin g) C') : MvPowerSeries (Fin (g + 1)) C' :=
  fun I => if I 0 = k then coeff (Finsupp.tail I) u else 0

theorem seriesAddFirstVar_eq_seriesMulFirstVarPow_zero (u : MvPowerSeries (Fin g) C') : seriesAddFirstVar u = seriesMulFirstVarPow 0 u := rfl

theorem coeff_seriesMulFirstVarPow (k : ℕ) (u : MvPowerSeries (Fin g) C') (I : Fin (g + 1) →₀ ℕ) :
    coeff I (seriesMulFirstVarPow k u) = if I 0 = k then coeff (Finsupp.tail I) u else 0 := rfl

theorem coeff_shift_cons (k j : ℕ) (u : MvPowerSeries (Fin g) C') (J : Fin g →₀ ℕ) :
    coeff (Finsupp.cons j J) (seriesMulFirstVarPow k u) = if j = k then coeff J u else 0 := by
  rw [coeff_seriesMulFirstVarPow, Finsupp.cons_zero, Finsupp.tail_cons]

theorem slice_shift (k j : ℕ) (u : MvPowerSeries (Fin g) C') :
    seriesSliceFirstVar (seriesMulFirstVarPow k u) j = if j = k then u else 0 := by
  ext J
  change coeff (Finsupp.cons j J) (seriesMulFirstVarPow k u) = _
  rw [coeff_shift_cons]
  split_ifs <;> simp

theorem seriesMulFirstVarPow_mem {r : ℝ} (k : ℕ) {u : MvPowerSeries (Fin g) C'}
    (hu : MvPowerSeries.IsRestricted (fun _ : Fin g => r) u) :
    MvPowerSeries.IsRestricted (fun _ : Fin (g + 1) => r) (seriesMulFirstVarPow k u) := by
  have hu' := hu.const_mul (r ^ k)
  rw [mul_zero] at hu'
  unfold MvPowerSeries.IsRestricted
  rw [tendsto_nhds] at hu' ⊢
  intro S hS h0
  have hfin := hu' S hS h0
  rw [Filter.mem_cofinite] at hfin ⊢
  refine (hfin.image (Finsupp.cons k)).subset ?_
  intro I hI
  simp only [Set.mem_compl_iff, Set.mem_preimage] at hI
  by_cases hk : I 0 = k
  · obtain ⟨J, rfl⟩ : ∃ J, I = Finsupp.cons k J := ⟨Finsupp.tail I, by rw [← hk, Finsupp.cons_tail]⟩
    refine ⟨J, ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage]
    rw [coeff_shift_cons, if_pos rfl, finsupp_cons_prod_pow] at hI
    convert hI using 1
    ring_nf
  · exfalso
    apply hI
    rw [coeff_seriesMulFirstVarPow, if_neg hk, norm_zero, zero_mul]
    exact h0

theorem seriesAddFirstVar_mem_tateAlgebra {r : ℝ} {u : MvPowerSeries (Fin g) C'}
    (hu : MvPowerSeries.IsRestricted (fun _ : Fin g => r) u) :
    seriesAddFirstVar u ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) :=
  seriesMulFirstVarPow_mem 0 hu

theorem finsupp_prod_const_pow_eq_pow_sum {r : ℝ} (I : Fin g →₀ ℕ) :
    I.prod (fun (_ : Fin g) e => r ^ e) = r ^ (∑ i, I i) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum]

theorem tateConst_mul {ρ : Fin g → ℝ} (a b : C') :
    tateConst ρ a * tateConst ρ b = tateConst ρ (a * b) :=
  Subtype.ext (by simp [tateConst, map_mul])

theorem tateConst_pow {ρ : Fin g → ℝ} (a : C') (k : ℕ) :
    tateConst ρ a ^ k = tateConst ρ (a ^ k) :=
  Subtype.ext (by simp [tateConst, map_pow])

theorem tateConst_one {ρ : Fin g → ℝ} : tateConst ρ (1 : C') = 1 :=
  Subtype.ext (by simp [tateConst])

theorem exists_eq_div_of_gaussNorm_denominator_one {r : ℝ} (hr : 0 < r) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
    (c : C') (hc : ‖c‖ = r) (x : tateGaussField C' g (fun _ : Fin g => r)) :
    ∃ h s : polyradiusTateAlgebra C' g (fun _ : Fin g => r),
      polyradiusGaussNorm (fun _ : Fin g => r) (s : MvPowerSeries (Fin g) C') = 1 ∧
      x = algebraMap _ _ h / algebraMap _ _ s := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (fun _ : Fin g => r)) x
  have hb0 : (b : MvPowerSeries (Fin g) C') ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hb (Subtype.ext h0)
  obtain ⟨I, hI⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm (fun _ => hr) b.2 hb0
  set l : C' := coeff I (b : MvPowerSeries (Fin g) C') * c ^ (∑ i, I i) with hl
  have hln : ‖l‖ = polyradiusGaussNorm (fun _ : Fin g => r) (b : MvPowerSeries (Fin g) C') := by
    rw [← hI, hl, norm_mul, norm_pow, hc, finsupp_prod_const_pow_eq_pow_sum]
  have hpos : 0 < ‖l‖ := hln ▸ polyradiusGaussNorm_pos (fun _ => hr) b.2 hb0
  have hl0 : l ≠ 0 := norm_pos_iff.1 hpos
  have hk0 : algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
      (tateConst _ l⁻¹) ≠ 0 := by
    rw [← norm_pos_iff, norm_algebraMap_tateConst, norm_inv]
    exact inv_pos.2 hpos
  refine ⟨a * tateConst _ l⁻¹, b * tateConst _ l⁻¹, ?_, ?_⟩
  · rw [← norm_algebraMap_tateGaussField_eq_gaussNorm, map_mul, norm_mul, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateConst, norm_inv, hln]
    exact mul_inv_cancel₀ (hln ▸ hpos.ne')
  · rw [map_mul, map_mul, mul_div_mul_right _ _ hk0]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
