import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.Transposition

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
open GeneralLinearForms.ArchimedeanWhittaker hiding sg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.HaarGroupIntegrability

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem md_sg_mul (i : Fin n) (t : 𝕜) : md ((sg i : 𝕜ˣ).val * t) = md t := by
  unfold md; rw [norm_mul, norm_sign_val, one_mul]

theorem norm_lrow_dg_sg_mul (x : GL (Fin n) 𝕜) : ‖ArchimedeanWhittaker.lastRow₃ (dg sg * x)‖ = ‖ArchimedeanWhittaker.lastRow₃ x‖ := by
  have e : ArchimedeanWhittaker.lastRow₃ (dg sg * x) = ((-1 : 𝕜) ^ (n - 1)) • ArchimedeanWhittaker.lastRow₃ x := by
    funext b
    simp only [ArchimedeanWhittaker.lastRow₃, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · have e1 : (dg sg * x).val a b = (sg a : 𝕜ˣ).val * x.val a b := by
        show ((diagonal fun i => (sg i : 𝕜ˣ).val) * x.val : Matrix (Fin n) (Fin n) 𝕜) a b = _
        rw [diagonal_mul]
      have e2 : a.val = n - 1 := by omega
      rw [e1]; simp [sg, e2]
    · simp
  rw [e, norm_smul]; simp

theorem modulus_det_diagonal_sign_mul (x : GL (Fin n) 𝕜) : md (dg sg * x).val.det = md x.val.det := by
  have e : (dg sg * x).val.det = (∏ i : Fin n, (sg i : 𝕜ˣ).val) * x.val.det := by
    show ((diagonal fun i => (sg i : 𝕜ˣ).val) * x.val : Matrix (Fin n) (Fin n) 𝕜).det = _
    rw [det_mul, det_diagonal]
  unfold md
  rw [e, norm_mul, norm_prod]; simp [norm_sign_val]

theorem innerIntegral_sign_mul (F : GL (Fin n) 𝕜 → ℂ) (o : GL (Fin n) 𝕜) (t : Fin n → 𝕜) :
    inI (fun x => F (dg sg * x)) o t = inI F o fun i => (sg i : 𝕜ˣ).val * t i := by
  have hm : ReductionTheory.MatApi 𝕜 n := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 n
  unfold inI
  by_cases h : ∀ i, t i ≠ 0
  · have h' : ∀ i, (sg i : 𝕜ˣ).val * t i ≠ 0 := fun i => mul_ne_zero (Units.ne_zero (sg i : 𝕜ˣ)) (h i)
    rw [dif_pos h, dif_pos h']
    have e : dg (fun i => Units.mk0 _ (h' i)) = dg sg * dg fun i => Units.mk0 _ (h i) := by
      rw [← hm.dg.1]; congr 1; funext i; ext; rfl
    rw [e, mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [mp, md_sg_mul]
  · have h' : ¬ ∀ i, (sg i : 𝕜ˣ).val * t i ≠ 0 := fun c => h fun i hi => c i (by rw [hi, mul_zero])
    rw [dif_neg h, dif_neg h']

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurePreserving_sign_mul (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (i : Fin n) : MeasurePreserving (fun x : 𝕜 => (sg i : 𝕜ˣ).val * x) μ μ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  rcases neg_one_pow_eq_or 𝕜 i.val with h | h
  · have e : (fun x : 𝕜 => (sg i : 𝕜ˣ).val * x) = id := by funext x; simp [sg, h]
    rw [e]; exact MeasurePreserving.id μ
  · have e : (fun x : 𝕜 => (sg i : 𝕜ˣ).val * x) = Neg.neg := by funext x; simp [sg, h]
    rw [e]; exact Measure.measurePreserving_neg μ

theorem Un_comp_dg_sg_mul (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] {W : GL (Fin n) 𝕜 → ℂ} (h : IsWeightedSquareIntegrable μ ν W) :
    IsWeightedSquareIntegrable μ ν fun g => W (dg sg * g) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨ε, hε, A, hA⟩ := h
  refine ⟨ε, hε, A, ?_⟩
  unfold INi at hA ⊢
  have hp : MeasurePreserving (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => (p.1, fun i => (sg i : 𝕜ˣ).val * p.2 i))
      (ν.prod (Measure.pi fun _ => μ)) (ν.prod (Measure.pi fun _ => μ)) :=
    (MeasurePreserving.id ν).prod (measurePreserving_pi _ _ fun i => measurePreserving_sign_mul μ i)
  have h2 := hp.integrable_comp_of_integrable hA
  refine h2.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp]
  rw [← innerIntegral_sign_mul]
  congr 1
  funext x
  simp only [mp, norm_lrow_dg_sg_mul, modulus_det_diagonal_sign_mul]

end GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
