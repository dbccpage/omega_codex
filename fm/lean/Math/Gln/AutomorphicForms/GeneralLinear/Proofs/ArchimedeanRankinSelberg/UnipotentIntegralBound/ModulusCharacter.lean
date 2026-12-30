import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

lemma scal (hsc : St_sc) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) {ι : Type} [Fintype ι] (c : ι → 𝕜) (hc : ∀ p, c p ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (fun z p => c p * z p) = (∏ p, ENNReal.ofReal (md (c p))⁻¹) • Measure.pi fun _ : ι => μ := by
  have hm : Measurable (fun (z : ι → 𝕜) p => c p * z p) := measurable_pi_lambda fun p => (measurable_pi_apply p).const_mul _
  have k0 : ∀ p, ENNReal.ofReal (md (c p))⁻¹ ≠ 0 := fun p => by
    have : 0 < md (c p) := by unfold md; have := norm_pos_iff.2 (hc p); positivity
    simp [this]
  have K0 : (∏ p, ENNReal.ofReal (md (c p))⁻¹) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => k0 p
  have K1 : (∏ p, ENNReal.ofReal (md (c p))⁻¹) ≠ ⊤ := (ENNReal.prod_lt_top fun p _ => ENNReal.ofReal_lt_top).ne
  have key : (Measure.pi fun _ : ι => μ) = (∏ p, ENNReal.ofReal (md (c p))⁻¹)⁻¹ • (Measure.pi fun _ : ι => μ).map (fun z p => c p * z p) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have : (fun (z : ι → 𝕜) p => c p * z p) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun p => (c p * ·) ⁻¹' s p := by
      ext z; simp
    rw [this, Measure.pi_pi]
    have e : ∀ p, μ ((c p * ·) ⁻¹' s p) = ENNReal.ofReal (md (c p))⁻¹ * μ (s p) := fun p => by
      rw [← Measure.map_apply (measurable_const_mul _) (hs p), hsc 𝕜 μ hμ (c p) (hc p)]; rfl
    simp only [e, Finset.prod_mul_distrib, smul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel K0 K1, one_mul]
  conv_rhs => rw [key]
  rw [smul_smul, ENNReal.mul_inv_cancel K0 K1, one_smul]

lemma cnt (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (x p.1.2 / x p.1.1)⁻¹ = ∏ i : Fin n, x i ^ ((n : ℝ) - 1 - 2 * i.val) := by
  have h1 : ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (x p.1.2 / x p.1.1)⁻¹ = ∏ p : Fin n × Fin n, if p.1 < p.2 then (x p.2 / x p.1)⁻¹ else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) (fun p => (x p.2 / x p.1)⁻¹)]
  have h2 : ∀ p : Fin n × Fin n, (if p.1 < p.2 then (x p.2 / x p.1)⁻¹ else 1) = (if p.1 < p.2 then x p.1 else 1) * (if p.1 < p.2 then (x p.2)⁻¹ else 1) := fun p => by
    split_ifs
    · rw [inv_div, div_eq_mul_inv]
    · simp
  rw [h1, Finset.prod_congr rfl fun p _ => h2 p, Finset.prod_mul_distrib, ← Finset.univ_product_univ, Finset.prod_product, Finset.prod_product_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have c1 : (Finset.univ.filter fun b : Fin n => i < b).card = n - 1 - i.val := by
    rw [show (Finset.univ.filter fun b : Fin n => i < b) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
  have c2 : (Finset.univ.filter fun a : Fin n => a < i).card = i.val := by
    rw [show (Finset.univ.filter fun a : Fin n => a < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  rw [c1, c2, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (hx i).le, ← Real.rpow_add (hx i)]
  congr 1
  have := i.2
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

end GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
