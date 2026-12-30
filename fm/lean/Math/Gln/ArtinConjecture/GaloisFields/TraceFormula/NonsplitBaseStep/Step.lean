import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitBaseStep.UnipotentCommutation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitBaseStep.OrbitalReduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepZero
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ}

def gT (g : Q.x.G r) : Q.x.G r :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero g.valᵀ (by rw [Matrix.det_transpose]; exact Matrix.GeneralLinearGroup.det_ne_zero g)

theorem gT_val_eq_transpose (g : Q.x.G r) : (gT Q g).val = g.valᵀ := rfl

theorem integral_column_substitution (j : ℕ) (hrj : r ≤ j) (hjn : j < n) (g : Q.x.G r) (hat : (Fin r → Q.x.K) → ℂ)
    (T M : Matrix (Fin n) (Fin n) Q.x.K) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (c : ℂ) :
    ∫ z, hat ((g⁻¹).val *ᵥ z) * (Φ (Q.act T (M * Q.nCol n r j z * Q.ul n g.val)) * c) ∂Measure.pi (fun _ => Q.Dx.dx) =
      ((‖g.val.det‖ : ℝ) : ℂ) * ((∫ w, hat w * Φ (Q.act (Q.act T (M * Q.ul n g.val)) (Q.nCol n r j w))
        ∂Measure.pi (fun _ => Q.Dx.dx)) * c) := by
  have e := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.subst_vecMul Q.Dx (gT Q g) (fun z => Φ (Q.act T (M * Q.nCol n r j z * Q.ul n g.val)) * c) hat
  have h1 : ((gT Q g)⁻¹).val = (g⁻¹).valᵀ := by
    rw [Matrix.coe_units_inv, Matrix.coe_units_inv, gT_val_eq_transpose, Matrix.transpose_nonsing_inv]
  simp only [h1, gT_val_eq_transpose, Matrix.det_transpose, Matrix.vecMul_transpose] at e
  have e2 : ∀ z, hat ((g⁻¹).val *ᵥ z) * (Φ (Q.act T (M * Q.nCol n r j z * Q.ul n g.val)) * c) =
      Φ (Q.act T (M * Q.nCol n r j z * Q.ul n g.val)) * c * hat ((g⁻¹).val *ᵥ z) := fun z => mul_comm _ _
  simp only [e2]
  rw [e, ← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show ((‖g.val.det‖ : ℝ) : ℂ) * (Φ (Q.act T (M * Q.nCol n r j (g.val *ᵥ w) * Q.ul n g.val)) * c * hat w) =
    ((‖g.val.det‖ : ℝ) : ℂ) * (hat w * Φ (Q.act (Q.act T (M * Q.ul n g.val)) (Q.nCol n r j w)) * c)
  rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_assoc M (Q.ul n g.val) (Q.nCol n r j w), ul_mul_nCol Q hrj hjn, ← Matrix.mul_assoc]
  ring

theorem step {P₁ P₂ : Type} [MeasurableSpace P₁] [MeasurableSpace P₂] (μ₁ : Measure P₁) (μ₂ : Measure P₂)
    [SFinite μ₁] [SFinite μ₂] (u₁ : P₁ → Matrix (Fin n) (Fin n) Q.x.K) (u₂ : P₂ → Matrix (Fin n) (Fin n) Q.x.K)
    (S T : Matrix (Fin n) (Fin n) Q.x.K) {j : ℕ} (hrj : r < j) (hjn : j < n) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G r)
    (hint : ∀ Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ, Q.Test ω Ψ →
      Integrable (fun p => Ψ (Q.act S (u₁ p * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₁ p))) μ₁)
    (hH : Integrable (fun q : P₂ × (Fin r → Q.x.K) =>
      Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1)))
      (μ₂.prod (Measure.pi fun _ => Q.Dx.dx)))
    (C : ℂ)
    (hcore : ∀ x : Fin r → Q.x.K,
      ∫ p, Φ (Q.act S (u₁ p * Q.nRow n r j x * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁ =
        C * ∫ q : P₂ × (Fin r → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx))
    (η : (Fin r → Q.x.K) → ℂ) (hlc : IsLocallyConstant η) (hcs : HasCompactSupport η) :
    ∫ p, (∫ x, η x * Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) *
        conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁ =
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
  have hF := hfs (fun x => ∫ p, Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) *
      conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁) (fun x l hl => by simp only [hrow _ x l hl])
  beta_reduce at hF
  have e1 : ∀ p, (∫ x, η x * Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) =
      ∑ c ∈ Sf, w c * Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j c.out)) := fun p =>
    hfs (fun x => Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x))) (hrow _)
  have s1 : (∫ p, (∫ x, η x * Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) *
        conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁) =
      ∫ x, η x * (∫ p, Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) * conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁)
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
  have s2 : ∀ x : Fin r → Q.x.K, (∫ p, Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) *
        conj (Q.inertSuperdiagonalCharacter (u₁ p)) ∂μ₁) =
      C * ∫ q : P₂ × (Fin r → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * ((g⁻¹).val *ᵥ q.2) i)) : ℂ) *
          Φ (Q.act T (u₂ q.1 * Q.nCol n r j q.2 * Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (u₂ q.1))
          ∂μ₂.prod (Measure.pi fun _ => Q.Dx.dx) := fun x => by
    have h := hcore (x ᵥ* (g⁻¹).val)
    have e : ∀ q : P₂ × (Fin r → Q.x.K), (∑ i, (x ᵥ* (g⁻¹).val) i * q.2 i) = ∑ i, x i * ((g⁻¹).val *ᵥ q.2) i :=
      fun q => (Matrix.dotProduct_mulVec x _ q.2).symm
    simp only [e] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show Φ (Q.act (Q.act S (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) * _ =
      Φ (Q.act S (u₁ p * Q.nRow n r j (x ᵥ* (g⁻¹).val) * Q.ul n g.val)) * _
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

theorem main (hI2 : InertOrbitalIntegrable (F := F) (k := k)) (hCI : CoreIntSt (F := F) (k := k))
    (hcore : InertOrbitTwoSections (F := F) (k := k)) : InertFactoredStepZero (F := F) (k := k) := by
  intro G m r' hmr Q a εf rr lam hL hlam hNx hNy j hrj hjm hP
  have hP' : j + (r' + 1) ≤ m + 1 := hP
  obtain ⟨c, j', hc⟩ := hcore G m r' hmr Q a εf rr lam hL hlam hNx hNy j hrj hP'
  refine ⟨c, j', fun ω Φ hΦ η hlc hcs g => ?_⟩
  have := Q.Dx.haar
  have := Q.Dy.haar
  have i1 : SigmaFinite Q.Dy.dx := inferInstance
  have i2 : SigmaFinite Q.Dx.dx := inferInstance
  have h1 : SFinite (Q.muJ (m + 1) (r' + 1) (j - 1)) := by unfold QL.muJ; infer_instance
  have h2 : SFinite (Q.muJ (m + 1) (r' + 1) j) := by unfold QL.muJ; infer_instance
  rw [Oj2_eq_integral_muJ Q (j - 1) (by omega), Oj2_eq_integral_muJ Q j hP']
  refine step Q (Q.muJ (m + 1) (r' + 1) (j - 1)) (Q.muJ (m + 1) (r' + 1) j) (Q.uP (m + 1) (r' + 1) (j - 1))
    (Q.uP (m + 1) (r' + 1) j) (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) (j - 1)))
    (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)) hrj hjm hΦ g (fun Ψ hΨ => ?_)
    (hCI G m r' hmr Q ω Φ hΦ j hrj hP' g) _ (fun x => hc ω Φ hΦ x g) η hlc hcs
  have h := (hI2 G m r' hmr Q ω Ψ hΨ (j - 1) (by omega) (by omega) g).1
    (fun u => (tri_empty (n := m + 1) (r := r' + 1) (j0 := j - 1) (by omega)).elim u)
  rw [pU_eq_one_of_add_le Q (by omega), upperLeftEmbed_one Q, Matrix.one_mul] at h
  exact h

end ArtinGaloisProofs.InertOrbitStepZero
