import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.NormCharacterProductFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletNormCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → Group01Def1 → St_dir := by
  intro _ _ hbas _ hmk k _ _ m χ S hm hS
  have hb := hbas k
  set N : ℕ := m * ∏ v ∈ S, Ideal.absNorm v.asIdeal with hN
  have hN0 : N ≠ 0 := mul_ne_zero hm
    (Finset.prod_ne_zero_iff.mpr fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  have hNk : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  let M : (Ad k)ˣ := ru (Units.mk0 (N : k) hNk)
  have hM : ∀ v, pv v M.val = algebraMap k _ (N : k) := fun v => (hb.alg _).2.1 v
  have hval : ∀ (v : Pl k) (t : k), Valued.v (algebraMap k (v.adicCompletion k) t) = v.valuation k t :=
    fun v t => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t
  have nle : ∀ (v : Pl k) (a b : k), ‖algebraMap k (v.adicCompletion k) a‖ ≤ ‖algebraMap k (v.adicCompletion k) b‖ ↔
      v.valuation k a ≤ v.valuation k b := by
    intro v a b
    rw [((hb.nrm v _).2.2 _).1, hval, hval]
  have hNv : ∀ v ∈ S, (N : 𝓞 k) ∈ v.asIdeal := by
    intro v hv
    rw [hN, ← Finset.mul_prod_erase S _ hv]
    push_cast
    exact v.asIdeal.mul_mem_left _ (v.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _))
  have hlt : ∀ v ∈ S, v.valuation k (N : k) < 1 := by
    intro v hv
    rw [val_nat]; exact (v.valuation_lt_one_iff_mem _).mpr (hNv v hv)
  have hNm : ∀ v : Pl k, v.valuation k (N : k) ≤ v.valuation k (m : k) := by
    intro v
    rw [hN, Nat.cast_mul, map_mul]
    calc _ ≤ v.valuation k (m : k) * 1 := by
          refine mul_le_mul_right ?_ _
          rw [val_nat]; exact v.valuation_le_one _
      _ = _ := mul_one _
  refine hmk k S M _ ?_ ?_ ?_
  · intro v hv
    obtain ⟨u, hu⟩ := unit_norm m v (hS v hv)
    rw [← hu]; exact DirichletCharacter.unit_norm_eq_one χ u
  · intro v hv
    rw [hM]
    by_contra hh
    have h1 : ‖algebraMap k (v.adicCompletion k) 1‖ ≤ ‖algebraMap k (v.adicCompletion k) (N : k)‖ := by
      rw [map_one, norm_one]; exact not_lt.mp hh
    rw [nle, map_one] at h1
    exact absurd (hlt v hv) (not_lt.mpr h1)
  · rintro ξ ⟨h0, hsq, hc⟩
    have hc' : ∀ v ∈ S, v.valuation k (ξ - 1) ≤ v.valuation k (N : k) := by
      intro v hv
      have := hc v hv
      rw [hM, ← map_one (algebraMap k (v.adicCompletion k)), ← map_sub, nle] at this
      exact this
    have hk := key m hm χ ξ h0 hsq fun v hv =>
      (hc' v (by by_contra h; exact hS v h hv)).trans (hNm v)
    rw [← hk]
    refine finprod_congr fun v => ?_
    rw [finprod_eq_if, ordv, hval]
    split_ifs with hv
    · have hv' : v ∈ S := hv
      have h1 := Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (hc' v hv') (hlt v hv'))
      rw [add_sub_cancel] at h1
      rw [h1, WithZero.log_one, neg_zero, zpow_zero]
    · rfl

end GeneralLinearForms.Proofs₂.DirichletNormCharacter
