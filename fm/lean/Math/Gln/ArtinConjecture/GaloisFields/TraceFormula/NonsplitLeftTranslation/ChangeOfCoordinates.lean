import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.MeasurePreservingShears
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

theorem cX_Xh_eq_cX (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    cX Q (ShearedLowerCoordinates Q X cc yk) cc = cX Q X cc := by
  funext a
  simp only [cX, ShearedLowerCoordinates]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := t.isLt
  split_ifs <;> first | (exfalso; omega) | simp

def InverseShearCoordinates (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    Fin (j - 1 - r) × Fin r → Q.y.K := fun q =>
  X q + if h : L + 1 ≤ q.2.val ∧ n - r + q.2.val < n then cX Q X cc q.1 * wv Q yk ⟨n - r + q.2.val, h.2⟩ else 0

theorem cX_Xi_eq_cX (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    cX Q (InverseShearCoordinates Q X cc yk) cc = cX Q X cc := by
  funext a
  simp only [cX, InverseShearCoordinates]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := t.isLt
  split_ifs <;> first | (exfalso; omega) | simp

theorem inverseShearCoordinates_shearedLowerCoordinates (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    InverseShearCoordinates Q (ShearedLowerCoordinates Q X cc yk) cc yk = X := by
  funext q
  simp only [InverseShearCoordinates, cX_Xh_eq_cX]
  simp only [ShearedLowerCoordinates]
  split_ifs <;> ring

theorem Xh_Xi_eq_self (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    ShearedLowerCoordinates Q (InverseShearCoordinates Q X cc yk) cc yk = X := by
  funext q
  simp only [ShearedLowerCoordinates, cX_Xi_eq_cX]
  simp only [InverseShearCoordinates]
  split_ifs <;> ring

theorem cont_Xi (cc : Fin L → Q.y.K) :
    Continuous fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => InverseShearCoordinates Q p.1 cc p.2 := by
  refine continuous_pi fun q => ?_
  simp only [InverseShearCoordinates]
  split_ifs
  · exact ((continuous_apply q).comp continuous_fst).add
      (((continuous_apply _).comp ((continuous_cX Q cc).comp continuous_fst)).mul
        ((continuous_apply _).comp ((continuous_wv₂ Q).comp continuous_snd)))
  · exact ((continuous_apply q).comp continuous_fst).congr fun p => by simp

theorem measurePreserving_Xh (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    MeasurePreserving (fun X : Fin (j - 1 - r) × Fin r → Q.y.K => ShearedLowerCoordinates Q X cc yk)
      (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.Dy.dx) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  let P : Fin (j - 1 - r) × Fin r → Prop := fun q => q.2.val < L + 1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (j - 1 - r) × Fin r => Q.y.K) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) P
  let t : (∀ i : Subtype P, Q.y.K) → (∀ i : {i // ¬ P i}, Q.y.K) := fun a i =>
    if h : n - r + i.1.2.val < n then
      -(∑ k : Fin L, (if hk : k.val < r then a ⟨(i.1.1, ⟨k.val, hk⟩), by simp only [P]; omega⟩ else 0) * cc k) *
        wv Q yk ⟨n - r + i.1.2.val, h⟩ else 0
  have htm : Measurable t := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    simp only [t]
    split_ifs
    · refine Measurable.mul_const (Measurable.neg (Finset.measurable_sum _ fun k _ => ?_)) _
      split_ifs
      · exact (measurable_pi_apply _).mul_const _
      · exact measurable_const
    · exact measurable_const
  have hsk := shear_mp (μ := Measure.pi fun _ : Subtype P => Q.Dy.dx)
    (ν := Measure.pi fun _ : {i // ¬ P i} => Q.Dy.dx) (MeasurePreserving.id _) htm
  have hc := (he.symm e).comp (hsk.comp he)
  convert hc using 1
  funext X q
  simp only [Function.comp_apply, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, id,
    MeasurableEquiv.piEquivPiSubtypeProd_apply, ShearedLowerCoordinates, t, P, cX]
  by_cases h : q.2.val < L + 1
  · simp only [h, dif_pos]
    rw [dif_neg (by omega), add_zero]
  · simp only [h, dif_neg, not_false_eq_true, Pi.add_apply]
    split_ifs <;> first | (exfalso; omega) | ring

theorem meas_fd (cc : Fin L → Q.y.K) :
    Measurable fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => iwasawaCorrectedCoordinates Q p.1 0 p.2 cc :=
  (cont_fd Q cc).measurable

theorem measurable_iwasawaCorrectedCoordinates (cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K) :
    Measurable fun w : (TYk n r (j - 1) → Q.x.K) => iwasawaCorrectedCoordinates Q X 0 w cc :=
  Measurable.of_uncurry_left (f := fun (X : Fin (j - 1 - r) × Fin r → Q.y.K) (w : TYk n r (j - 1) → Q.x.K) =>
    iwasawaCorrectedCoordinates Q X 0 w cc) (meas_fd Q cc)

theorem measurable_iwasawaCorrectedCoordinates_fst (cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K) :
    Measurable fun w : (TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) => iwasawaCorrectedCoordinates Q X 0 w.1 cc :=
  (measurable_iwasawaCorrectedCoordinates Q cc X).comp measurable_fst

def thF (cc : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) : Q.SectionCoordinates n r (j - 1) :=
  (ShearedLowerCoordinates Q p.1 cc p.2.2.1, (iwasawaCorrectedCoordinates Q p.1 0 p.2.2.1 cc + p.2.1, (p.2.2.1, zh Q 0 p.2.2.1 cc + p.2.2.2)))

def thI (cc : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) : Q.SectionCoordinates n r (j - 1) :=
  (InverseShearCoordinates Q p.1 cc p.2.2.1, (p.2.1 - iwasawaCorrectedCoordinates Q (InverseShearCoordinates Q p.1 cc p.2.2.1) 0 p.2.2.1 cc, (p.2.2.1, p.2.2.2 - zh Q 0 p.2.2.1 cc)))

theorem measurable_thF (cc : Fin L → Q.y.K) : Measurable (thF Q (n := n) (r := r) (j := j) cc) := by
  have m1 : Measurable fun p : Q.SectionCoordinates n r (j - 1) => (p.1, p.2.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have m3 : Measurable fun p : Q.SectionCoordinates n r (j - 1) => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((continuous_shearedLowerCoordinates Q cc).measurable.comp m1).prodMk
    ((((cont_fd Q cc).measurable.comp m1).add (measurable_fst.comp measurable_snd)).prodMk
      (m3.prodMk (((cont_fz Q cc).measurable.comp m3).add (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

theorem measurable_thI (cc : Fin L → Q.y.K) : Measurable (thI Q (n := n) (r := r) (j := j) cc) := by
  have m1 : Measurable fun p : Q.SectionCoordinates n r (j - 1) => (p.1, p.2.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have m3 : Measurable fun p : Q.SectionCoordinates n r (j - 1) => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mX : Measurable fun p : Q.SectionCoordinates n r (j - 1) => InverseShearCoordinates Q p.1 cc p.2.2.1 := (cont_Xi Q cc).measurable.comp m1
  exact mX.prodMk
    (((measurable_fst.comp measurable_snd).sub ((cont_fd Q cc).measurable.comp (mX.prodMk m3))).prodMk
      (m3.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub ((cont_fz Q cc).measurable.comp m3))))

def thE (cc : Fin L → Q.y.K) : Q.SectionCoordinates n r (j - 1) ≃ᵐ Q.SectionCoordinates n r (j - 1) where
  toFun := thF Q cc
  invFun := thI Q cc
  left_inv p := by
    obtain ⟨X, yd, yk, z⟩ := p
    simp only [thF, thI, inverseShearCoordinates_shearedLowerCoordinates, add_sub_cancel_left]
  right_inv p := by
    obtain ⟨X, yd, yk, z⟩ := p
    simp only [thF, thI, Xh_Xi_eq_self, add_sub_cancel]
  measurable_toFun := measurable_thF Q cc
  measurable_invFun := measurable_thI Q cc

abbrev LeftTranslationFibreCoords (n r j : ℕ) : Type :=
  (TYd n r (j - 1) → Q.y.K) × ((TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))

abbrev muR (n r j : ℕ) : Measure (LeftTranslationFibreCoords Q n r j) :=
  (Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))

def fibreShiftMap (cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K) (p : LeftTranslationFibreCoords Q n r j) : LeftTranslationFibreCoords Q n r j :=
  (iwasawaCorrectedCoordinates Q X 0 p.2.1 cc + p.1, (p.2.1, zh Q 0 p.2.1 cc + p.2.2))

theorem measurePreserving_gX (cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K) :
    MeasurePreserving (fibreShiftMap Q (n := n) (r := r) (j := j) cc X) (muR Q n r j) (muR Q n r j) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have hψ := shear_mp (μ := Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx)
    (ν := Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) (MeasurePreserving.id _) (cont_fz Q cc).measurable
  exact shear_swap_mp (ν := Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) hψ (measurable_iwasawaCorrectedCoordinates_fst Q cc X)

theorem measurable_uncurry_gX (cc : Fin L → Q.y.K) :
    Measurable (Function.uncurry (fibreShiftMap Q (n := n) (r := r) (j := j) cc)) := by
  have m1 : Measurable fun q : (Fin (j - 1 - r) × Fin r → Q.y.K) × LeftTranslationFibreCoords Q n r j => (q.1, q.2.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have m3 : Measurable fun q : (Fin (j - 1 - r) × Fin r → Q.y.K) × LeftTranslationFibreCoords Q n r j => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact (((meas_fd Q cc).comp m1).add (measurable_fst.comp measurable_snd)).prodMk
    (m3.prodMk (((cont_fz Q cc).measurable.comp m3).add (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem mp1 (cc : Fin L → Q.y.K) :
    MeasurePreserving (fun p : Q.SectionCoordinates n r (j - 1) => (p.1, fibreShiftMap Q cc p.1 p.2)) (Q.muJ n r (j - 1)) (Q.muJ n r (j - 1)) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  haveI s1 : SFinite (Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) := inferInstance
  haveI s2 : SFinite (Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx) := inferInstance
  haveI s3 : SFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  haveI s4 : SFinite ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  haveI s5 : SFinite (muR Q n r j) := inferInstance
  haveI s6 : SFinite (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) := inferInstance
  exact MeasurePreserving.skew_product (MeasurePreserving.id (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx))
    (measurable_uncurry_gX Q cc) (Filter.Eventually.of_forall fun X => (measurePreserving_gX Q cc X).map_eq)

theorem mp2 (cc : Fin L → Q.y.K) :
    MeasurePreserving (fun p : Q.SectionCoordinates n r (j - 1) => (ShearedLowerCoordinates Q p.1 cc p.2.2.1, p.2)) (Q.muJ n r (j - 1)) (Q.muJ n r (j - 1)) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  haveI s1 : SFinite (Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) := inferInstance
  haveI s2 : SFinite (Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx) := inferInstance
  haveI s3 : SFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  haveI s4 : SFinite ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  haveI s5 : SFinite (muR Q n r j) := inferInstance
  haveI s6 : SFinite (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) := inferInstance
  exact fib_mp (μ := muR Q n r j) (T := fun (w : LeftTranslationFibreCoords Q n r j) (X : Fin (j - 1 - r) × Fin r → Q.y.K) => ShearedLowerCoordinates Q X cc w.2.1)
    ((continuous_shearedLowerCoordinates Q cc).measurable.comp (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    (fun w => measurePreserving_Xh Q cc w.2.1)

theorem thF_comp (cc : Fin L → Q.y.K) :
    thF Q (n := n) (r := r) (j := j) cc =
      (fun p : Q.SectionCoordinates n r (j - 1) => (ShearedLowerCoordinates Q p.1 cc p.2.2.1, p.2)) ∘ (fun p : Q.SectionCoordinates n r (j - 1) => (p.1, fibreShiftMap Q cc p.1 p.2)) := by
  funext p
  obtain ⟨X, yd, yk, z⟩ := p
  simp only [thF, fibreShiftMap, Function.comp_apply]

theorem measurePreserving_thE (cc : Fin L → Q.y.K) :
    MeasurePreserving (thE Q (n := n) (r := r) (j := j) cc) (Q.muJ n r (j - 1)) (Q.muJ n r (j - 1)) := by
  have h := (mp2 Q (n := n) (r := r) (j := j) cc).comp (mp1 Q (n := n) (r := r) (j := j) cc)
  rw [← thF_comp] at h
  exact h

theorem correctedSectionPoint_eq_thE (hLr : L < r) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n)
    (cc : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) : correctedSectionPoint Q cc p = thE Q cc p := by
  obtain ⟨X, yd, yk, z⟩ := p
  show correctedSectionPoint Q cc (X, yd, yk, z) = thF Q cc (X, yd, yk, z)
  simp only [correctedSectionPoint, thF]
  rw [iwasawaCorrectedCoordinates_eq_zero_add Q hLr hjn hrj hL h2r X yd yk cc, zh_eq_zh_zero_add Q z yk cc]

theorem leftCol_main (hl : j + r = n + L) (hL0 : 0 < L) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n)
    (y cc : Fin L → Q.y.K) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    ∫ p : Q.SectionCoordinates n r (j - 1), Ψ (Q.act (Q.LowerTranslatedPoint n r j L y)
        (Q.nCol n r j (Q.zc r L cc) * (Q.uP n r (j - 1) p * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p)) ∂Q.muJ n r (j - 1) = Q.OrbitalIntegralAtTranslatedPoint n r j L y Ψ M := by
  have hLr : L < r := by omega
  have hrj' : r + 1 < j := by omega
  have hL : n < j + r := by omega
  refine Eq.trans ?_ ((measurePreserving_thE Q cc).integral_comp'
    (fun q => Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) q * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q))))
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [← correctedSectionPoint_eq_thE Q hLr hjn hrj' hL h2r cc p, act_left Q hl hL0 h2r hrj hjn cc y p M, psi_hat Q hl hL0 h2r hrj hjn cc p]

end
end ArtinGaloisProofs.LeftColumnCoordinates
