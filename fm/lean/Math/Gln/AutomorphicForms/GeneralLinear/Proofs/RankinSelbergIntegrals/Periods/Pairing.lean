import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.PairingIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SymmetricFunctions.St_cos → SymmetricFunctions.St_adj → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 →
    ReductionTheory.St_sl → PairPeriodUnramifiedCharacter := by
  intro hq hP hcos hadj hB hC hL _ hO hS k _ _ _ n φ φ' χ u v a b e hn hφ hφ' hχ hce hsa hsb hz hper
  obtain ⟨ϖ, hϖ⟩ := (hP k n v).1
  have hlnd : Continuous (lnd : G k n → ℝ) := (hO k n).lnd.1
  have hF := sl_F hS hn u φ φ' hφ hφ' hχ hz v
  have he : e ≠ 0 := by
    intro h0
    have h1 := hce ϖ 1 hϖ
    rw [h0, zpow_one] at h1
    have h2 := hχ.abs (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1))
    rw [h1, norm_zero] at h2; exact zero_ne_one h2
  have hq0 : (0 : ℝ) < q v := lt_of_lt_of_le two_pos ((hq k).1 v)
  let P : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k) → ℂ := fun g h => per u (PairingIntegrand φ φ' χ v g h)
  refine hadj k v n ϖ P a b ((qs v (u * I))⁻¹ / e) hϖ hsa.1 hsb.1 ?_ ?_ ?_ ?_ ?_
  · show per u (PairingIntegrand φ φ' χ v 1 1) ≠ 0
    have : PairingIntegrand φ φ' χ v 1 1 = fun g => φ g * (φ' g * χ (GeneralLinearGroup.det g)) := funext fun z => by simp [PairingIntegrand]
    rw [this]; exact hper
  · intro x hx g h
    have h0 : Valued.v (GeneralLinearGroup.det x).val = WithZero.exp (-(0 : ℤ)) := by
      rw [valued_det_eq_one_of_integral v hx, neg_zero, WithZero.exp_zero]
    have hχx : χ (GeneralLinearGroup.det (finitePlaceEmbedding v x : G k n)) = 1 := by
      have := character_det_localEmbedding hP v hce x 0 h0; rwa [zpow_zero] at this
    have hlx : lnd (finitePlaceEmbedding v x : G k n) = 0 := by
      rw [logNormDet_localEmbedding₂ (hC k n) (hL k), (((hB k).nrm v _).2.1 0).1 h0]; simp
    refine ⟨?_, ?_, ?_⟩
    · show per u _ = per u _
      congr 1; funext z; simp only [PairingIntegrand]; rw [map_mul (finitePlaceEmbedding v), ← mul_assoc z, hsa.2.1 x hx]
    · show per u _ = per u _
      congr 1; funext z; simp only [PairingIntegrand]; rw [map_mul (finitePlaceEmbedding v), ← mul_assoc z, hsb.2.1 x hx]
    · show per u (PairingIntegrand φ φ' χ v (x * g) (x * h)) = per u (PairingIntegrand φ φ' χ v g h)
      have : PairingIntegrand φ φ' χ v (x * g) (x * h) = fun z => PairingIntegrand φ φ' χ v g h (z * finitePlaceEmbedding v x) := funext fun z => by
        simp only [PairingIntegrand, map_mul (finitePlaceEmbedding v), map_mul GeneralLinearGroup.det, map_mul χ, mul_assoc, hχx, mul_one]
      rw [this, (hF g h).2, hlx]; simp
  · intro i hi g h
    have hval : Valued.v (GeneralLinearGroup.det (blockScalarDiagonal i ϖ : GL (Fin n) _)).val = WithZero.exp (-(i : ℤ)) := by
      rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ hi ϖ, Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]
      congr 1; simp
    have hχy : χ (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal i ϖ) : G k n)) = e ^ i := by
      rw [character_det_localEmbedding hP v hce _ i hval, zpow_natCast]
    have hly : lnd (finitePlaceEmbedding v (blockScalarDiagonal i ϖ) : G k n) = -(i * Real.log (q v)) := by
      rw [logNormDet_localEmbedding₂ (hC k n) (hL k), (((hB k).nrm v _).2.1 i).1 hval, Real.log_zpow]; push_cast; ring
    have hei : e ^ i ≠ 0 := pow_ne_zero _ he
    have : PairingIntegrand φ φ' χ v (blockScalarDiagonal i ϖ * g) (blockScalarDiagonal i ϖ * h) =
        fun z => (e ^ i)⁻¹ * PairingIntegrand φ φ' χ v g h (z * finitePlaceEmbedding v (blockScalarDiagonal i ϖ)) := funext fun z => by
      simp only [PairingIntegrand, map_mul (finitePlaceEmbedding v), map_mul GeneralLinearGroup.det, map_mul χ, hχy, mul_assoc]
      field_simp
    show per u (PairingIntegrand φ φ' χ v (blockScalarDiagonal i ϖ * g) (blockScalarDiagonal i ϖ * h)) = ((qs v (u * I))⁻¹ / e) ^ i * per u (PairingIntegrand φ φ' χ v g h)
    rw [this, per_smul, (hF g h).2, hly, ← mul_assoc]
    congr 1
    rw [qs, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne'), ← Complex.ofReal_log hq0.le, ← Complex.exp_neg,
      div_pow, ← Complex.exp_nat_mul, div_eq_inv_mul]
    congr 1; congr 1; push_cast; ring
  · intro i hi g h
    have hOf := orb_fin hcos v i ϖ hϖ hi
    show ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), per u (PairingIntegrand φ φ' χ v (g * y.out) h) =
      √(q v) ^ (i * (n - i)) * a.esymm i * per u (PairingIntegrand φ φ' χ v g h)
    rw [hecke_per hlnd u _ hOf _ (fun y => (hF _ h).1), ← per_smul]
    congr 1; funext z
    have hs := hsa.2.2 ϖ hϖ i hi (z * finitePlaceEmbedding v g)
    have e1 : ∑ y ∈ hOf.toFinset, φ (z * finitePlaceEmbedding v (g * y.out)) = √(q v) ^ (i * (n - i)) * a.esymm i * φ (z * finitePlaceEmbedding v g) := by
      rw [← hs]; unfold hecke; rw [finsum_mem_eq_finite_toFinset_sum _ hOf]
      exact Finset.sum_congr rfl fun y _ => by rw [map_mul (finitePlaceEmbedding v), mul_assoc]
    simp only [PairingIntegrand]
    rw [finsum_mem_eq_finite_toFinset_sum _ hOf, ← Finset.sum_mul, e1]; ring
  · intro i hi g h
    have hOf := orb_fin hcos v i ϖ hϖ hi
    show ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), per u (PairingIntegrand φ φ' χ v g (h * y.out)) =
      √(q v) ^ (i * (n - i)) * b.esymm i * per u (PairingIntegrand φ φ' χ v g h)
    rw [hecke_per hlnd u _ hOf _ (fun y => (hF g _).1), ← per_smul]
    congr 1; funext z
    have hs := hsb.2.2 ϖ hϖ i hi (z * finitePlaceEmbedding v h)
    have e1 : ∑ y ∈ hOf.toFinset, φ' (z * finitePlaceEmbedding v (h * y.out)) = √(q v) ^ (i * (n - i)) * b.esymm i * φ' (z * finitePlaceEmbedding v h) := by
      rw [← hs]; unfold hecke; rw [finsum_mem_eq_finite_toFinset_sum _ hOf]
      exact Finset.sum_congr rfl fun y _ => by rw [map_mul (finitePlaceEmbedding v), mul_assoc]
    simp only [PairingIntegrand]
    rw [finsum_mem_eq_finite_toFinset_sum _ hOf]
    simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, e1]; ring

end GeneralLinearForms.Proofs₂.PairingPeriod
