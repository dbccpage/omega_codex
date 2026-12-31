import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.FlatCoordinates
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem pi_nsmul {ι K : Type} [Fintype ι] [MeasurableSpace K] (μ : ι → Measure K) [∀ i, SigmaFinite (μ i)]
    (w : ι → ℝ≥0) : Measure.pi (fun i => w i • μ i) = (∏ i, w i) • Measure.pi μ := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_finset_prod,
    Finset.prod_mul_distrib]

def sc {K : Type} [Field K] {n r m : ℕ} (tw : K) : I6 n r m → K
  | .inr (.inr (.inr (.inl p))) => if p.1.1.val = m - r then tw⁻¹ else 1
  | _ => 1

theorem sc_ne {K : Type} [Field K] {n r m : ℕ} {tw : K} (h : tw ≠ 0) (t : I6 n r m) : sc tw t ≠ 0 := by
  rcases t with (t | (t | ((t | t) | (t | t)))) <;> simp only [sc] <;> (try split_ifs) <;> simp [h]

def rho {n r m : ℕ} (cq tn : ℝ≥0) : I6 n r m → ℝ≥0
  | .inr (.inr (.inl (.inl p))) => if p.1.1.val = m - r then cq else 1
  | .inr (.inr (.inr (.inl p))) => if p.1.1.val = m - r then tn * cq else 1
  | _ => 1

theorem prod_rho {n r m : ℕ} (cq tn : ℝ≥0) (h : cq * (tn * cq) = 1) : ∏ t : I6 n r m, rho cq tn t = 1 := by
  simp only [Fintype.prod_sum_type, rho, Finset.prod_const_one, one_mul, mul_one]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p _ => by split_ifs <;> simp [h]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def cq : ℝ≥0 := Real.toNNReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ)))
theorem splitQuotientMeasure_eq : Q.splitQuotientMeasure = cq Q • Q.D.dx := by
  rw [ENNReal.smul_def]; rfl
theorem normalizer_mul_nnnorm_mul_normalizer_eq_one : cq Q * (‖(2 : Q.x.K) * Q.dv‖₊ * cq Q) = 1 := by
  have tp : 0 < ‖(2 : Q.x.K) * Q.dv‖ := norm_pos_iff.2 (ArtinGaloisProofs.a5x_xs2.tw_ne Q)
  apply NNReal.coe_injective
  simp only [cq, NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ (Real.rpow_nonneg tp.le _), NNReal.coe_one]
  set t := ‖(2 : Q.x.K) * Q.dv‖
  calc t ^ (-(1 / 2 : ℝ)) * (t * t ^ (-(1 / 2 : ℝ))) = t ^ (-(1 / 2 : ℝ)) * (t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
        rw [Real.rpow_one]
    _ = t ^ (-(1 / 2 : ℝ) + ((1 : ℝ) + -(1 / 2 : ℝ))) := by rw [Real.rpow_add tp, Real.rpow_add tp]
    _ = 1 := by norm_num

variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)

theorem key (t : I6 n r (j - 1)) :
    ENNReal.ofReal ‖sc (2 * Q.dv) t‖⁻¹ • flatSectionMeasureFamily Q n r j (bwd hr hj t) =
      rho (cq Q) ‖(2 : Q.x.K) * Q.dv‖₊ t • sixfoldMeasureFamily Q n r (j - 1) t := by
  rcases t with (t | (t | ((t | t) | (t | t))))
  · simp [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
  · simp [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
  · simp only [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
    split_ifs <;> simp [splitQuotientMeasure_eq]
  · simp only [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
    split_ifs <;> simp
  · simp only [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
    split_ifs
    · show ENNReal.ofReal ‖(2 * Q.dv)⁻¹‖⁻¹ • Q.splitQuotientMeasure = ((‖(2 : Q.x.K) * Q.dv‖₊ * cq Q : ℝ≥0)) • Q.D.dx
      rw [norm_inv, inv_inv, splitQuotientMeasure_eq, ENNReal.smul_def, ENNReal.smul_def, smul_smul, ← coe_nnnorm,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    · simp
  · simp only [sc, bwd, rho, sixfoldMeasureFamily, flatSectionMeasureFamily]
    split_ifs <;> simp

def eqv : FlatSectionIndex n r j ≃ I6 n r (j - 1) := ⟨fwd hr hj, bwd hr hj, backward_forward_flatSectionIndex hr hj, forward_backward_sixfoldIndex hr hj⟩

def ScaledCoordinateExchange : (FlatSectionIndex n r j → Q.x.K) ≃ᵐ (I6 n r (j - 1) → Q.x.K) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Q.x.K) (eqv hr hj)).trans
    (MeasurableEquiv.piCongrRight fun t => MeasurableEquiv.mulLeft₀ (sc (2 * Q.dv) t) (sc_ne (ArtinGaloisProofs.a5x_xs2.tw_ne Q) t))

theorem scaledCoordinateExchange_apply (a : FlatSectionIndex n r j → Q.x.K) (s : FlatSectionIndex n r j) :
    ScaledCoordinateExchange Q hr hj a (fwd hr hj s) = sc (2 * Q.dv) (fwd hr hj s) * a s := by
  show sc (2 * Q.dv) (fwd hr hj s) * MeasurableEquiv.piCongrLeft (fun _ => Q.x.K) (eqv hr hj) a (eqv hr hj s) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]

theorem measurePreserving_scaledCoordinateExchange : MeasurePreserving (ScaledCoordinateExchange Q hr hj) (Measure.pi (flatSectionMeasureFamily Q n r j)) (Measure.pi (sixfoldMeasureFamily Q n r (j - 1))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Q.x.K) (eqv hr hj)) (Measure.pi (flatSectionMeasureFamily Q n r j))
      (Measure.pi fun t => flatSectionMeasureFamily Q n r j (bwd hr hj t)) := by
    convert measurePreserving_piCongrLeft (fun t => flatSectionMeasureFamily Q n r j (bwd hr hj t)) (eqv hr hj) using 2
    funext s
    exact congrArg _ (backward_forward_flatSectionIndex hr hj s).symm
  have h2 : MeasurePreserving (fun (b : I6 n r (j - 1) → Q.x.K) t => sc (2 * Q.dv) t * b t)
      (Measure.pi fun t => flatSectionMeasureFamily Q n r j (bwd hr hj t))
      (Measure.pi fun t => rho (cq Q) ‖(2 : Q.x.K) * Q.dv‖₊ t • sixfoldMeasureFamily Q n r (j - 1) t) :=
    measurePreserving_pi _ _ fun t => by
      have := isAddHaarMeasure_flatSectionMeasureFamily Q n r j (bwd hr hj t)
      exact ⟨measurable_const_mul _, by rw [SymplecticTransfer.addHaar_map_mul_left_local _ (sc_ne (ArtinGaloisProofs.a5x_xs2.tw_ne Q) t), key]⟩
  rw [pi_nsmul, prod_rho _ _ (normalizer_mul_nnnorm_mul_normalizer_eq_one Q), one_smul] at h2
  exact h2.comp h1

end ArtinGaloisProofs.TriangularShearMeasure
