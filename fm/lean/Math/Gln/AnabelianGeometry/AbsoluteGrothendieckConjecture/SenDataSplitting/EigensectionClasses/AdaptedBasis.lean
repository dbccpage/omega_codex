import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SplittingConsequences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.FieldExtension

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
  {w : Fin R → Fin R → PowerSeries CC} {δ : Fin R → Fin h → ℤ_[p]}

theorem dd_series_smul (f : PowerSeries CC) (v : Fin R → PowerSeries CC) : dd β δ (f • v) = f * dd β δ v := by
  simp [dd, Finset.mul_sum, mul_assoc]

theorem dd_map_sub (v v' : Fin R → PowerSeries CC) : dd β δ (v - v') = dd β δ v - dd β δ v' := by
  simp [dd, sub_mul, Finset.sum_sub_distrib]

theorem dd_finset_sum {ι : Type} (s : Finset ι) (v : ι → Fin R → PowerSeries CC) :
    dd β δ (∑ i ∈ s, v i) = ∑ i ∈ s, dd β δ (v i) := by
  simp only [dd, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem eigensectionClass_odeFirst {t : PowerSeries CC} {y : CC} (ht : X * derivative (R := CC) t = (1 + C y * X) * t) :
    ∃ c : CC, t = C c * X * es y := by
  have h0 : constantCoeff t = 0 := by simpa using (congrArg constantCoeff ht).symm
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr h0
  have h1 : (X : PowerSeries CC) * (X * (derivative (R := CC) g - C y * g)) = 0 := by
    rw [Derivation.leibniz, derivative_X] at ht
    simp only [smul_eq_mul] at ht
    linear_combination ht
  have h2 := sub_eq_zero.mp (((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left X_ne_zero))).resolve_left X_ne_zero)
  exact ⟨constantCoeff g, by rw [mul_assoc, mul_left_comm, ← series_eq_of_derivative_equation h2]⟩

theorem dd_eigensection_equation (hH : ∀ v, dd β δ (ThetaConnection T v) = X * derivative (R := CC) (dd β δ v)) {y : CC}
    {v : Fin R → PowerSeries CC} (hv : IsEig β T y v) : ∃ c : CC, dd β δ v = C c * X * es y := by
  refine eigensectionClass_odeFirst ?_
  rw [← hH, ← dd_series_smul]
  congr 1
  exact funext hv.2

theorem hol_dd_of_hol (hc : holomorphicClosureProperties β) {v : Fin R → PowerSeries CC} (hv : ∀ r, Hol β (v r)) : Hol β (dd β δ v) :=
  (holomorphicSubring hc).sum_mem fun r _ => (holomorphicSubring hc).mul_mem (hv r) ((holomorphicSubring hc).sub_mem (eigensection_hol_es _) (holomorphicSubring hc).one_mem)

theorem adapted_basis_auxiliary_lemma (hc : holomorphicClosureProperties β) (hL3 : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y)
    (hH : ∀ v, dd β δ (ThetaConnection T v) = X * derivative (R := CC) (dd β δ v)) (hδ : ∃ r, β (δ r) ≠ 0) (hs : Split p β T x w) :
    ∃ x' w' i0, Split p β T x' w' ∧ x' i0 = 0 ∧ dd β δ (w' i0) = X ∧ ∀ i, i ≠ i0 → dd β δ (w' i) = 0 := by
  classical
  obtain ⟨hT, hC, hw, A1, A2, hA, h1, h2⟩ := hs
  choose c hcc using fun i => dd_eigensection_equation hH (hw i)
  have hE : ∀ i, c i ≠ 0 → ∃ a, x i = β a := fun i hi => by
    obtain ⟨a, ha⟩ := hL3 (x i) (C (c i) * X) (mul_ne_zero (by simpa using hi) X_ne_zero)
      ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (hol_X hc.zero))
      (by rw [mul_comm, ← hcc]; exact hol_dd_of_hol hc (hw i).1)
    exact ⟨a, by rw [ha, zero_add]⟩
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨r, hr⟩ := hδ
    have h3 : (X : PowerSeries CC) • (Pi.single r 1 : Fin R → PowerSeries CC) =
        ∑ i, (A2 *ᵥ Pi.single r 1) i • w i := by
      rw [← mulVec_w, mulVec_mulVec, ← h2, smul_mulVec, one_mulVec]
    have h4 := congrArg (dd β δ) h3
    rw [dd_series_smul, dd_finset_sum] at h4
    simp only [dd_series_smul, hcc, hn, map_zero, zero_mul, mul_zero, Finset.sum_const_zero] at h4
    have h5 : es (β (δ r)) - 1 = 0 := by
      simpa [dd, Pi.single_apply] using (mul_eq_zero.mp h4).resolve_left X_ne_zero
    have h6 := eigensection_derivative_es (β (δ r))
    rw [sub_eq_zero.mp h5] at h6
    exact hr (by simpa using h6.symm)
  obtain ⟨a0, ha0⟩ := hE i0 hi0
  let u : Fin R → PowerSeries CC := (C (c i0)⁻¹ : PowerSeries CC) • es (β (-a0)) • w i0
  have hCs : ∀ (t : CC) (v : Fin R → PowerSeries CC), (C t : PowerSeries CC) • v = t • v := fun t v => by
    funext r
    simp [smul_eq_C_mul]
  have hu : IsEig β T 0 u := by
    have h3 := isEig_es_smul hc (hw i0) (-a0)
    rw [show x i0 + β (-a0) = 0 by rw [ha0, hc.neg, add_neg_cancel]] at h3
    show u ∈ eigensectionSubmodule₃ hc T 0
    simp only [u, hCs]
    exact (eigensectionSubmodule₃ hc T 0).smul_mem _ h3
  have hdu : dd β δ u = X := by
    simp only [u, dd_series_smul, hcc, hc.neg, ← ha0]
    have e1 : es (-x i0) * es (x i0) = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
    have e2 : (C (c i0)⁻¹ : PowerSeries CC) * C (c i0) = 1 := by rw [← map_mul, inv_mul_cancel₀ hi0, map_one]
    linear_combination (C (c i0)⁻¹ * C (c i0) * X) * e1 + X * e2
  let g : Fin R → PowerSeries CC := fun i => C (c i) * es (x i)
  have hg : ∀ i, Hol β (g i) ∧ IsEig β T (x i) (g i • u) := fun i => by
    by_cases hi : c i = 0
    · simp only [g, hi, map_zero, zero_mul, zero_smul]
      exact ⟨(holomorphicSubring hc).zero_mem, (eigensectionSubmodule₃ hc T (x i)).zero_mem⟩
    · obtain ⟨a, ha⟩ := hE i hi
      have h3 := isEig_es_smul hc hu a
      rw [zero_add, ← ha] at h3
      refine ⟨(holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (ha ▸ eigensection_hol_es a), ?_⟩
      show _ ∈ eigensectionSubmodule₃ hc T (x i)
      simp only [g, mul_smul, hCs]
      exact (eigensectionSubmodule₃ hc T (x i)).smul_mem _ h3
  let w' : Fin R → Fin R → PowerSeries CC := fun i => if i = i0 then u else w i - g i • u
  let B : Matrix (Fin R) (Fin R) (PowerSeries CC) := fun l i => if l = i0 then g i else if l = i then 1 else 0
  have hw0 : w i0 = g i0 • u := by
    simp only [u, g, smul_smul, hc.neg, ← ha0]
    have e1 : es (-x i0) * es (x i0) = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
    have e2 : (C (c i0)⁻¹ : PowerSeries CC) * C (c i0) = 1 := by rw [← map_mul, inv_mul_cancel₀ hi0, map_one]
    rw [show C (c i0) * es (x i0) * (C (c i0)⁻¹ * es (-x i0)) = 1 by
      linear_combination (C (c i0)⁻¹ * C (c i0)) * e1 + e2, one_smul]
  have hB : (Matrix.of w)ᵀ = (Matrix.of w')ᵀ * B := by
    ext r i : 2
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    by_cases hi : i = i0
    · rw [Finset.sum_eq_zero fun l hl => by simp [B, hi, (Finset.mem_erase.mp hl).1]]
      simp [B, w', hi, hw0, mul_comm]
    · rw [Finset.sum_eq_single i (fun l hl hli => by simp [B, hli, (Finset.mem_erase.mp hl).1])
        (fun hl => absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hl)]
      simp [B, w', hi, mul_comm]
  have hBh : ∀ l i, B l i ∈ holomorphicSubring hc := fun l i => by
    simp only [B]
    split_ifs
    · exact (hg i).1
    · exact (holomorphicSubring hc).one_mem
    · exact (holomorphicSubring hc).zero_mem
  refine ⟨fun i => if i = i0 then 0 else x i, w', i0, ⟨hT, hC, fun i => ?_, B * A1, B * A2, fun i j => ⟨?_, ?_⟩,
    by rw [← Matrix.mul_assoc, ← hB, h1], by rw [← Matrix.mul_assoc, ← hB, h2]⟩, by simp, by simp [w', hdu],
    fun i hi => ?_⟩
  · by_cases hi : i = i0
    · simpa [w', hi] using hu
    · simp only [w', if_neg hi]
      exact (eigensectionSubmodule₃ hc T (x i)).sub_mem (hw i) (hg i).2
  · exact show ∑ l, B i l * A1 l j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun l _ => (holomorphicSubring hc).mul_mem (hBh i l) (hA l j).1
  · exact show ∑ l, B i l * A2 l j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun l _ => (holomorphicSubring hc).mul_mem (hBh i l) (hA l j).2
  · simp only [w', if_neg hi, dd_map_sub, dd_series_smul, hdu, hcc, g]
    ring

def ddLinearMap (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) :
    (Fin R → PowerSeries CC) →ₗ[CC] PowerSeries CC where
  toFun := dd β δ
  map_add' := fun a b => by simp [dd, add_mul, Finset.sum_add_distrib]
  map_smul' := fun c a => by simp [dd, Finset.smul_sum]

open Classical in
theorem finrank_eig_eq_finrank_kernel_add_ite (hc : holomorphicClosureProperties β) (hE : EigBasis p β T x w) {i0 : Fin R} (h0 : x i0 = 0) (h1 : dd β δ (w i0) = X)
    (h2 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (y : CC) :
    Module.finrank CC (Eig β T y) = Module.finrank CC (KK β T δ y) + if Eqv β 0 y then 1 else 0 := by
  obtain ⟨hsp, hm, hfd, -⟩ := hE.2.2.2.2 y
  have hk : LinearMap.ker (ddLinearMap β δ) ⊓ Eig β T y = KK β T δ y := by
    ext v
    rw [mem_KK_iff_isEig_and_dd_eq_zero hc, Submodule.mem_inf, hm, and_comm]
    rfl
  have hr := LinearMap.finrank_range_add_finrank_ker ((ddLinearMap β δ).domRestrict (Eig β T y))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_comm, hk] at hr
  rw [← hr, add_comm]
  congr 1
  rw [hsp, Submodule.map_span]
  split_ifs with hy
  · have e : Submodule.span CC (ddLinearMap β δ '' {v | ∃ i, Eqv β (x i) y ∧ v = es (y - x i) • w i}) =
        Submodule.span CC {es y * X} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
        show dd β δ _ ∈ _
        by_cases hi : i = i0
        · rw [dd_series_smul, hi, h1, h0, sub_zero]
          exact Submodule.subset_span rfl
        · rw [dd_series_smul, h2 i hi, mul_zero]
          exact Submodule.zero_mem _
      · rintro _ rfl
        exact ⟨_, ⟨i0, h0 ▸ hy, rfl⟩, show dd β δ _ = _ by rw [dd_series_smul, h1, h0, sub_zero]⟩
    rw [e, finrank_span_singleton (mul_ne_zero (eigensection_es_ne_zero y) X_ne_zero)]
  · have e : Submodule.span CC (ddLinearMap β δ '' {v | ∃ i, Eqv β (x i) y ∧ v = es (y - x i) • w i}) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      show dd β δ _ = _
      rw [dd_series_smul, h2 i (fun e => hy (by rwa [e, h0] at hi)), mul_zero]
    rw [e, finrank_bot]

open Classical in
theorem finrank_kernel_eq_card_filter_eqv (hc : holomorphicClosureProperties β) (hE : EigBasis p β T x w) {i0 : Fin R} (h0 : x i0 = 0) (h1 : dd β δ (w i0) = X)
    (h2 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (y : CC) :
    Module.finrank CC (KK β T δ y) = ((Finset.univ.erase i0).filter fun i => Eqv β (x i) y).card := by
  have h3 := finrank_eig_eq_finrank_kernel_add_ite hc hE h0 h1 h2 y
  rw [(hE.2.2.2.2 y).2.2.2, ← Finset.insert_erase (Finset.mem_univ i0), Finset.filter_insert, h0] at h3
  split_ifs at h3 with hy
  · rw [Finset.card_insert_of_notMem (by simp)] at h3
    omega
  · omega

end
end AbsoluteGrothendieck.W71.Ch
