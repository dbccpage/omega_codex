import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.MinimalPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.IntegralElements
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UltrametricLinearAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup

theorem root : Root := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hH w ψ v γ y d hy he h0 hs
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hH.one; omega⟩
  have hn : 1 ≤ n := by have := hH.one; omega
  have hdeg := SlopeMinimalPolynomial.deg (E := k) (L := Ew k w) (Valued.v : Valuation (Ew k w) _) ψ γ y d hy he h0 hs
  refine ⟨hdeg.1, ?_⟩
  have h10 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := fun e => by simp [Fin.ext_iff] at e
  have hd0 : Valued.v (d 0 0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hs _ _ h10 h10))
  obtain ⟨a, ha⟩ := w.valuation_surjective k (Valued.v (d 0 0))
  have hva : Valued.v (algebraMap k (Ew k w) a) = Valued.v (d 0 0) := by
    rw [← ha]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hd0 ha.symm
  set c : Ew k w := algebraMap k (Ew k w) a⁻¹ with hc
  have hvc : Valued.v c * Valued.v (d 0 0) = 1 := by
    rw [hc, map_inv₀, map_inv₀, hva, inv_mul_cancel₀ hd0]
  have hvc0 : Valued.v c ≠ 0 := left_ne_zero_of_mul_eq_one hvc
  set γ' : B := algebraMap k B a⁻¹ * γ
  set d' := c • d
  have he' : ψ (1 ⊗ₜ γ') * y = y * d' := by
    have : (1 : Ew k w) ⊗ₜ[k] γ' = c • ((1 : Ew k w) ⊗ₜ[k] γ) := by
      show (1 : Ew k w) ⊗ₜ[k] (algebraMap k B a⁻¹ * γ) = _
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, hc, algebraMap_smul]
    rw [this, map_smul, Matrix.smul_mul, he, Matrix.mul_smul]
  have h0' : ∀ i, i ≠ 0 → d' i 0 = 0 := fun i hi => by simp [d', h0 i hi]
  have h1' : Valued.v (d' 0 0) = 1 := by simp only [d', Matrix.smul_apply, smul_eq_mul, map_mul]; exact hvc
  have hs' : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d' i j) < 1 := fun i j hi hj => by
    rw [← h1']; simp only [d', Matrix.smul_apply, smul_eq_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hs i j hi hj) (zero_lt_iff.2 hvc0)
  have hs'' : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d' i j) < Valued.v (d' 0 0) := fun i j hi hj => by
    rw [h1']; exact hs' i j hi hj
  have hdeg' := SlopeMinimalPolynomial.deg (E := k) (L := Ew k w) (Valued.v : Valuation (Ew k w) _) ψ γ' y d' hy he' h0' hs''
  have hcf := UltrametricSlopeMatrices.coeffs (Valued.v : Valuation (Ew k w) _) d' h0' h1' hs'
  set m := minpoly k γ
  set m' := minpoly k γ'
  have hint : IsIntegral k γ := Algebra.IsIntegral.isIntegral γ
  have hint' : IsIntegral k γ' := Algebra.IsIntegral.isIntegral γ'
  have hvk : ∀ i, w.valuation k (m'.coeff i) = Valued.v (d'.charpoly.coeff i) := fun i => by
    rw [← hdeg'.2, coeff_map, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w]; rfl
  have hmm' : m' = m.scaleRoots a⁻¹ := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint') ((monic_scaleRoots_iff _).2
      (minpoly.monic hint)) (minpoly.dvd k γ' (scaleRoots_aeval_eq_zero (minpoly.aeval k γ))) ?_).symm
    rw [natDegree_scaleRoots, hdeg.1, hdeg'.1]
  have hroot : ∀ lam : Qb, aeval lam m = 0 ↔ aeval ((a⁻¹ : k) * lam) m' = 0 := by
    intro lam
    constructor
    · intro h; rw [hmm']; exact scaleRoots_aeval_eq_zero (r := a⁻¹) h
    · intro h
      rw [hmm'] at h
      have := scaleRoots_aeval_eq_zero (r := a) h
      rw [← scaleRoots_mul, inv_mul_cancel₀ ha0, scaleRoots_one] at this
      have key : algebraMap k Qb a * (algebraMap k Qb a⁻¹ * lam) = lam := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
      rw [← key]; exact this
  obtain ⟨μ₀, ⟨hμ₀, u₀, hu₀⟩, huniq⟩ := IntegralAtPlaceElements.unit_root v n m' (minpoly.monic hint') hdeg'.1
    ((hvk n).trans hcf.1) (fun i hi => (hvk i).trans_lt (hcf.2 i hi))
  have hinv : ∀ t : Qb, algebraMap k Qb a⁻¹ * (algebraMap k Qb a * t) = t := fun t => by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
  have hr0 : aeval (algebraMap k Qb a * μ₀) m = 0 := by
    rw [hroot]; show aeval (algebraMap k Qb a⁻¹ * _) m' = 0; rw [hinv]; exact hμ₀
  refine ⟨algebraMap k Qb a * μ₀, ⟨hr0, fun a' ha' => ?_⟩, ?_⟩
  · have hwa' : w.valuation k a' = Valued.v (d 0 0) := by
      rw [← ha']; exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a').symm
    have ha'0 : a' ≠ 0 := by rintro rfl; rw [map_zero] at hwa'; exact hd0 hwa'.symm
    have hr : w.valuation k (a / a') = 1 := by
      rw [map_div₀, ha, hwa', div_self hd0]
    obtain ⟨x, hx, -, hxu⟩ := IntegralAtPlaceElements.exists_closureValuationRing_of_valuation_le_one v (a / a') hr.le
    refine ⟨(hxu hr).unit * u₀, ?_⟩
    rw [Units.val_mul, map_mul, IsUnit.unit_spec, hx, ← hu₀, ← mul_assoc]
    congr 1
    show algebraMap k Qb a = algebraMap k Qb a' * algebraMap k Qb (a / a')
    rw [← map_mul, mul_div_cancel₀ _ ha'0]
  · rintro lam ⟨hl, hp⟩
    obtain ⟨u', hu'⟩ := hp a hva
    have hμ' : aeval (ClosureValuationRing.toQ v.P u') m' = 0 := by
      have := (hroot lam).1 hl
      rwa [hu', show ((a⁻¹ : k) : Qb) = algebraMap k Qb a⁻¹ from rfl,
        show ((a : k) : Qb) = algebraMap k Qb a from rfl, hinv] at this
    have := huniq (ClosureValuationRing.toQ v.P u') ⟨hμ', u', rfl⟩
    rw [hu', this]; rfl
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
