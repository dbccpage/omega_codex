import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem exists_continuation_equal_rank (hcon1 : St_con1) (hco1 : St_co1) (hm : St_mat) (hchar : St_char) (pos : 0 < n) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (v v' : AdelicBoundedContinuous k n)
    (r : (Fin n → EE k) → ℂ) (hrd : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r) (hr0 : r 0 = 0) (η η' : (Ad k)ˣ →* ℂ) (hη : IsChar η) (hη' : IsChar η')
    (Me : (Ad k)ˣ) (hMe : IsModulus₂ Set.univ Me) (hq : IsInvariantRationalUnipotentFromRow n (T v)) (hz : ∀ z g, T v (blockScalarDiagonal n z * g) = η z * T v g) (hq' : IsInvariantRationalUnipotentFromRow n v')
    (hz' : ∀ z g, v' (blockScalarDiagonal n z * g) = η' z * v' g) (hTow : Tow fun p g => cutoffCoefficient le_rfl (T v) r (cut Me) p g * co (-1) p v' g)
    (hHasAllGauges : HasAllGauges (cutoffCoefficient le_rfl (T v) r (cut Me))) :
    ∃ (u : ℝ) (P : ℂ) (K' : ℝ), Cont (fun g => cutoffCoefficient le_rfl (T v) r (cut Me) 0 g * co (-1) 0 v' g) 0 (1 + u * I) P K' := by
  obtain ⟨u1, hu1⟩ := (hchar k).2 η hη
  obtain ⟨u2, hu2⟩ := (hchar k).2 η' hη'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have hu : ∀ y : ℝ, η (zr k y) * η' (zr k y) = exp (-(n * ((u1 + u2) / n : ℝ) * y) * I) := by
    intro y
    rw [hu1, hu2, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hTs : ∀ x, T (r x • v) = r x • T v := fun x => map_smul T _ _
  obtain ⟨C1, hC1⟩ := hcon1 k n (AdelicBoundedContinuous k n) (fun x => r x • v) pos (hrd.smul contDiff_const) hrc.smul_right (by simp [hr0])
  obtain ⟨P, hCont, -⟩ := hC1 Me (PairIntegralEqualRank.Lop T v' 1 ForcedZerosRankinSelberg.isChar_one) ((u1 + u2) / n) _ hMe
    (fun x => ⟨PairIntegralEqualRank.Lop_inv T v' 1 ForcedZerosRankinSelberg.isChar_one _ (fun γ g hγ => by
        rw [hTs]
        show r x • T v (rat γ * g) = r x • T v g
        rw [hq γ g hγ]) hq', fun y g => by
      rw [PairIntegralEqualRank.Lop_cen hm T v' 1 ForcedZerosRankinSelberg.isChar_one _ η η' (fun z g => by
        rw [hTs]
        show r x • T v (blockScalarDiagonal n z * g) = η z * (r x • T v g)
        rw [hz, smul_eq_mul, smul_eq_mul]; ring) hz' _ rfl, hu]⟩) hTow
    (PairIntegralEqualRank.hasAllGauges_mul_bounded hHasAllGauges (fun p g => co (-1) p v' g) ‖v'‖ fun p g => PairIntegralEqualRank.co_bd hco1 _ _ _ _)
    (fun g => by
      show cutoffCoefficient le_rfl (T v) r (cut Me) (n - 1) g * co (-1) (n - 1) v' g = _
      unfold cutoffCoefficient
      rw [(hco1 k n 1).top (n - 1) _ (by omega), (hco1 k n (-1)).top (n - 1) _ (by omega), (hm _ n).reductionTheoryField1.1]
      split_ifs
      · rw [PairIntegralEqualRank.Lop_apply, hTs]
        show _ = r (pinf ∘ lastRow₄ g) • T v g * _
        simp only [MonoidHom.one_apply, mul_one, smul_eq_mul]
      · rw [zero_mul])
  exact ⟨_, P, _, hCont⟩

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
