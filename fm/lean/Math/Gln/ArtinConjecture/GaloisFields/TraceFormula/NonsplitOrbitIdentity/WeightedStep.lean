import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitBaseStep.Step
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_a59
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.InertOrbitStepZero

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ}

theorem step1 {P₁ P₂ : Type} [MeasurableSpace P₁] [MeasurableSpace P₂] (μ₁ : Measure P₁) (μ₂ : Measure P₂)
    [SFinite μ₁] [SFinite μ₂] (u₁ : P₁ → Matrix (Fin n) (Fin n) Q.x.K) (u₂ : P₂ → Matrix (Fin n) (Fin n) Q.x.K)
    (S₁ : P₁ → Matrix (Fin n) (Fin n) Q.x.K) (w₁ : P₁ → ℂ) (T : Matrix (Fin n) (Fin n) Q.x.K) {j : ℕ} (hrj : r < j) (hjn : j < n) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G r)
    (hint : ∀ Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ, Q.Test ω Ψ →
      Integrable (fun p => Ψ (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) * w₁ p) μ₁)
    (hH : Integrable (fun q : P₂ × (Fin r → Q.x.K) =>
      Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
      (μ₂.prod (Measure.pi fun _ => Q.Dx.dx)))
    (C : ℂ)
    (hcore : ∀ x : Fin r → Q.x.K,
      ∫ p, Φ (Q.act (S₁ p) (u₁ p * Q.nRow n r j x * Q.ul n g.val)) * w₁ p ∂μ₁ =
        C * ∫ q : P₂ × (Fin r → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx))
    (η : (Fin r → Q.x.K) → ℂ) (hlc : IsLocallyConstant η) (hcs : HasCompactSupport η) :
    ∫ p, (∫ x, η x * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) *
        w₁ p ∂μ₁ =
      C * ((‖g.val.det‖ : ℝ) : ℂ) *
      ∫ q, (∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        Φ (Q.act (Q.act T (u₂ q * Q.ul n g.val)) (Q.nCol n r j z)) ∂Measure.pi fun _ => Q.Dx.dx) *
        conj (Q.inertSuperdiagonalCharacter (u₂ q)) ∂μ₂ := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have hψ : Continuous fun t : Q.x.K => (Q.Dx.ψ t : ℂ) := continuous_subtype_val.comp Q.Dx.cont
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  have hW : {l : Fin r → Q.x.K | Q.nRow n r j l ∈ V} ∈ 𝓝 (0 : Fin r → Q.x.K) :=
    (nRow_cont Q).continuousAt.preimage_mem_nhds (by rw [nRow_zero]; exact hV)
  obtain ⟨L, hLW, Sf, w, hfs⟩ := fs (Measure.pi fun _ => Q.Dx.dx) η hlc hcs _ hW
  have hrow : ∀ s x, ∀ l ∈ L, Φ (Q.act s (Q.nRow n r j (x + l))) = Φ (Q.act s (Q.nRow n r j x)) :=
    fun s x l hl => by rw [← nRow_mul Q hrj, ← ArtinGaloisProofs.TestFunctionAverage.act_mul, hinv _ _ (hLW hl)]
  have hinvR : ∀ y : Fin r → Q.x.K, Q.nRow n r j y * Q.nRow n r j (-y) = 1 := fun y => by
    rw [nRow_mul Q hrj, add_neg_cancel, nRow_zero]
  have hinvL : ∀ y : Fin r → Q.x.K, Q.nRow n r j (-y) * Q.nRow n r j y = 1 := fun y => by
    rw [nRow_mul Q hrj, neg_add_cancel, nRow_zero]
  have hgi : (g⁻¹).val * g.val = 1 := Units.inv_mul g
  have hF := hfs (fun x => ∫ p, Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) *
      w₁ p ∂μ₁) (fun x l hl => by simp only [hrow _ x l hl])
  beta_reduce at hF
  have e1 : ∀ p, (∫ x, η x * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) =
      ∑ c ∈ Sf, w c * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j c.out)) := fun p =>
    hfs (fun x => Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x))) (hrow _)
  have s1 : (∫ p, (∫ x, η x * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) *
        w₁ p ∂μ₁) =
      ∫ x, η x * (∫ p, Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) * w₁ p ∂μ₁)
        ∂Measure.pi fun _ => Q.Dx.dx := by
    rw [hF]
    simp only [e1, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only [mul_assoc])
    · intro c _
      exact ((hint _ (test_act Q hΦ (hinvR c.out) (hinvL c.out))).const_mul (w c)).congr
        (Eventually.of_forall fun p => by simp only [mul_assoc])
  have s2 : ∀ x : Fin r → Q.x.K, (∫ p, Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) *
        w₁ p ∂μ₁) =
      C * ∫ q : P₂ × (Fin r → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx) := fun x => by
    have h := hcore (x ᵥ* (g⁻¹).val)
    have e : ∀ q : P₂ × (Fin r → Q.x.K), (∑ i, (x ᵥ* (g⁻¹).val) i * q.2 i) = ∑ i, x i * ((g⁻¹).val *ᵥ q.2) i :=
      fun q => (Matrix.dotProduct_mulVec x _ q.2).symm
    simp only [e] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) * _ =
      Φ (Q.act (S₁ p) (u₁ p * Q.nRow n r j (x ᵥ* (g⁻¹).val) * Q.ul n g.val)) * _
    rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_assoc (u₁ p) (Q.ul n g.val),
      ul_mul_nRow Q hrj hjn.le g.val (g⁻¹).val hgi, ← Matrix.mul_assoc]
  have hmv : Continuous fun z : (Fin r → Q.x.K) × (Fin r → Q.x.K) => (g⁻¹).val *ᵥ z.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have hφ : Continuous fun z : (Fin r → Q.x.K) × (Fin r → Q.x.K) =>
      (Q.Dx.ψ (-(∑ i, z.1 i * ((g⁻¹).val *ᵥ z.2) i)) : ℂ) :=
    hψ.comp ((continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp hmv)).neg)
  have hφm : AEStronglyMeasurable (fun z : (Fin r → Q.x.K) × (P₂ × (Fin r → Q.x.K)) =>
      (Q.Dx.ψ (-(∑ i, z.1 i * ((g⁻¹).val *ᵥ z.2.2) i)) : ℂ))
      ((Measure.pi fun _ => Q.Dx.dx).prod (μ₂.prod (Measure.pi fun _ => Q.Dx.dx))) :=
    (hφ.stronglyMeasurable.comp_measurable (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable
  have hint3 : Integrable (Function.uncurry fun (x : Fin r → Q.x.K) (q : P₂ × (Fin r → Q.x.K)) =>
      η x * ((Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
        Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))))
      ((Measure.pi fun _ => Q.Dx.dx).prod (μ₂.prod (Measure.pi fun _ => Q.Dx.dx))) := by
    refine (((eta_int Q.Dx hlc hcs).mul_prod hH).bdd_mul hφm (c := 1)
      (Eventually.of_forall fun z => le_of_eq (Circle.norm_coe _))).congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
  have s3 : (∫ x, η x * (C * ∫ q : P₂ × (Fin r → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx)) ∂Measure.pi fun _ => Q.Dx.dx) =
      C * ∫ q : P₂ × (Fin r → Q.x.K),
        (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        (Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
        ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx) := by
    have e : ∀ x : Fin r → Q.x.K, η x * (C * ∫ q : P₂ × (Fin r → Q.x.K),
          (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx)) =
        C * ∫ q : P₂ × (Fin r → Q.x.K), η x * ((Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx) :=
      fun x => by rw [integral_const_mul]; ring
    simp only [e]
    rw [integral_const_mul, integral_integral_swap hint3]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show (∫ x, η x * ((Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
          ∂Measure.pi fun _ => Q.Dx.dx) = _
    beta_reduce
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hint4 : Integrable (fun q : P₂ × (Fin r → Q.x.K) =>
      (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        (Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))))
      (μ₂.prod (Measure.pi fun _ => Q.Dx.dx)) :=
    hH.bdd_mul ((((hat_cont Q.Dx hlc hcs).comp (continuous_const.matrix_mulVec continuous_id)).stronglyMeasurable.comp_measurable
      measurable_snd).aestronglyMeasurable)
      (Eventually.of_forall fun q => hat_bdd Q.Dx _)
  have s4 : (∫ q : P₂ × (Fin r → Q.x.K),
        (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        (Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
        ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx)) =
      ((‖g.val.det‖ : ℝ) : ℂ) * ∫ q, (∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        Φ (Q.act (Q.act T (u₂ q * Q.ul n g.val)) (Q.nCol n r j z)) ∂Measure.pi fun _ => Q.Dx.dx) *
        conj (Q.inertSuperdiagonalCharacter (u₂ q)) ∂μ₂ := by
    rw [integral_prod _ hint4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact integral_column_substitution Q j hrj.le hjn g (fun z => ∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx)
      T (u₂ q) Φ (conj (Q.inertSuperdiagonalCharacter (u₂ q)))
  rw [s1]
  simp only [s2]
  rw [s3, s4]
  ring

end ArtinGaloisProofs.a5y_a59
