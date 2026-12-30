import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaValueBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma coneDeterminant_smul_eq (s : ℝ) (y : X.H) : X.detProduct₂ (s • y) = s ^ (N * X.Φ.card) * X.detProduct₂ y := by
  simp only [Setup.detProduct₂, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.det_smul, Fintype.card_fin]
  have hc : (s ^ N) ^ X.Φ.card = ∏ _σ : X.Φ, s ^ N := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [pow_mul, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

def ConeAsCompactUnion (C : Set X.H) : Set X.H :=
  ⋃ n : ℕ, (fun p : ℝ × X.H => p.1 • p.2) '' (Set.Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) ×ˢ C)

lemma Sc_meas {C : Set X.H} (hC : IsCompact C) : MeasurableSet (ConeAsCompactUnion X C) :=
  MeasurableSet.iUnion fun _ => ((isCompact_Icc.prod hC).image continuous_smul).isClosed.measurableSet

lemma mem_Sc {C : Set X.H} {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ C) : r • x ∈ ConeAsCompactUnion X C := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max r r⁻¹)
  refine Set.mem_iUnion.2 ⟨n, (r, x), ⟨⟨?_, ?_⟩, hx⟩, rfl⟩
  · rw [inv_le_comm₀ (by positivity) hr]
    linarith [le_max_right r r⁻¹]
  · linarith [le_max_left r r⁻¹]

lemma Sc_mem {C : Set X.H} {x : X.H} (hx : x ∈ ConeAsCompactUnion X C) : ∃ r : ℝ, 0 < r ∧ ∃ y ∈ C, x = r • y := by
  obtain ⟨n, p, ⟨hp, hpC⟩, rfl⟩ := Set.mem_iUnion.1 hx
  exact ⟨p.1, lt_of_lt_of_le (by positivity) hp.1, p.2, hpC, rfl⟩

lemma Sc_cone {C : Set X.H} (hC : C ⊆ X.cone) : ConeAsCompactUnion X C ⊆ X.cone := fun x hx => by
  obtain ⟨r, hr, y, hy, rfl⟩ := Sc_mem X hx
  exact smul_cone X hr (hC hy)

lemma key_ineq {r ρ c2 e Rr : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hc2 : 0 ≤ c2) (hρr : ρ ≤ c2 * r) (hR : 0 ≤ Rr)
    (j M : ℕ) (hM : |e| + j + Rr ≤ M) :
    r ^ e * (max 1 r) ^ j * (min r r⁻¹) ^ M ≤ (1 + c2) ^ Rr * (1 + ρ) ^ (-Rr) := by
  have h1c : 0 < 1 + c2 := by linarith
  rcases le_total 1 r with h | h
  · rw [max_eq_right h, min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
    have e1 : r ^ e * r ^ j * r⁻¹ ^ M = r ^ (e + j - M) := by
      rw [Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    rw [e1]
    have e2 : r ^ (e + j - M) ≤ r ^ (-Rr) := Real.rpow_le_rpow_of_exponent_le h (by linarith [le_abs_self e])
    refine e2.trans ?_
    have e3 : (1 + ρ) ≤ (1 + c2) * r := by nlinarith
    have e4 : ((1 + c2) * r) ^ (-Rr) ≤ (1 + ρ) ^ (-Rr) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) e3 (by linarith)
    rw [Real.mul_rpow h1c.le hr.le] at e4
    calc r ^ (-Rr) = (1 + c2) ^ Rr * ((1 + c2) ^ (-Rr) * r ^ (-Rr)) := by
          rw [← mul_assoc, ← Real.rpow_add h1c, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
  · rw [max_eq_left h, min_eq_left (h.trans ((one_le_inv₀ hr).2 h)), one_pow, mul_one]
    have e1 : r ^ e * r ^ M = r ^ (e + M) := by rw [Real.rpow_add hr, Real.rpow_natCast]
    rw [e1]
    have e2 : r ^ (e + M) ≤ 1 := Real.rpow_le_one hr.le h (by linarith [neg_abs_le e])
    refine e2.trans ?_
    have e3 : (1 + c2) ^ (-Rr) ≤ (1 + ρ) ^ (-Rr) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by linarith)
    calc (1 : ℝ) = (1 + c2) ^ Rr * (1 + c2) ^ (-Rr) := by
          rw [← Real.rpow_add h1c, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)

end ArtinGaloisProofs.ThetaIntegralHolomorphy
