import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.TestFunctionContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

set_option linter.unusedSectionVars false
open scoped ENNReal NNReal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

section gen
variable {x : LocalCorrespondence.LF} {r : ℕ}

theorem glue {Y : Type} [MeasurableSpace Y] (f : (IwasawaIndex x r × IwasawaIndex x r) × Y → ℂ)
    (hf : ∀ m : (Fin r → ℤ) × (Fin r → ℤ), Measurable fun y : (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) × Y =>
      f ((((m.1, y.1.1) : IwasawaIndex x r), ((m.2, y.1.2) : IwasawaIndex x r)), y.2)) : Measurable f := by
  have hFg : Measurable (fun q : ((Fin r → ℤ) × (Fin r → ℤ)) × ((RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) × Y) =>
      f ((((q.1.1, q.2.1.1) : IwasawaIndex x r), ((q.1.2, q.2.1.2) : IwasawaIndex x r)), q.2.2)) :=
    measurable_from_prod_countable_right hf
  have he : Measurable (fun w : (IwasawaIndex x r × IwasawaIndex x r) × Y =>
      (((w.1.1.1, w.1.2.1), ((w.1.1.2, w.1.2.2), w.2)) : ((Fin r → ℤ) × (Fin r → ℤ)) × ((RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) × Y))) := by
    have a1 : Measurable fun w : (IwasawaIndex x r × IwasawaIndex x r) × Y => w.1.1 := measurable_fst.fst
    have a2 : Measurable fun w : (IwasawaIndex x r × IwasawaIndex x r) × Y => w.1.2 := measurable_fst.snd
    have b1 : Measurable fun i : IwasawaIndex x r => i.1 := measurable_fst (α := Fin r → ℤ) (β := RamanujanSelberg.KO x.v r)
    have b2 : Measurable fun i : IwasawaIndex x r => i.2 := measurable_snd (α := Fin r → ℤ) (β := RamanujanSelberg.KO x.v r)
    exact ((b1.comp a1).prodMk (b1.comp a2)).prodMk (((b2.comp a1).prodMk (b2.comp a2)).prodMk measurable_snd)
  exact hFg.comp he

theorem ev_iwasawaMatrix_mk (D : LocalCorrespondence.Ms x) (f : x.G r → ℂ) (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    ev f (IwasawaMatrix D ((μ, k) : IwasawaIndex x r)) = f (ArtinGaloisProofs.SplitLatticeFubini.ptG D μ k) := by
  unfold ev
  exact (dif_pos (det_Am_ne D ((μ, k) : IwasawaIndex x r))).trans (congrArg f (Units.ext rfl))

end gen

def SliceIntegratedIntegrand (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (i : IwasawaIndex Q.x r × IwasawaIndex Q.x r) (b : BB Q r × BB Q r) : ℂ :=
  ∫ y, Q.SplitUnfoldingIntegrand n r Φ (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) b y ∂Q.SplitSliceProductMeasure n r

def Kf (Q : QS G) (n r : ℕ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) (i : IwasawaIndex Q.x r × IwasawaIndex Q.x r) : ℂ :=
  dl i.1 * dl i.2 * ((((ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) : ℝ) : ℂ) ^ ρc n r) * (((ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) : ℝ) : ℂ) ^ s)) *
    (ev W₁ (IwasawaMatrix Q.D i.1) * ev W₂ (IwasawaMatrix Q.D i.2))

def gL (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ)
    (w : (IwasawaIndex Q.x r × IwasawaIndex Q.x r) × (BB Q r × BB Q r)) : ℂ :=
  Kf Q n r W₁ W₂ s w.1 * SliceIntegratedIntegrand Q n r Φ w.1 w.2

def RegroupCoords (Q : QS G) (r : ℕ) (w : Ω Q r) : (IwasawaIndex Q.x r × IwasawaIndex Q.x r) × (BB Q r × BB Q r) :=
  ((w.1.1, w.2.1), (w.1.2, w.2.2))

theorem ev_iwasawaMatrix {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (f : x.G r → ℂ) (i : IwasawaIndex x r) : ev f (IwasawaMatrix D i) = f (gA D i) :=
  dif_pos _

theorem whittaker_unitriangularUnit_mul (Q : QS G) {r : ℕ} {σ : LocalCorrespondence.Irr Q.x r} {W : Q.x.G r → ℂ} (hW : W ∈ σ.Wh Q.D.ψ) (b : QL.Tri r → Q.x.K)
    (g : Q.x.G r) : W (ArtinGaloisProofs.SplitUnfoldingJoin.unitriangularUnit Q b * g) = Q.splitUnipotentCharacter b * W g := by
  rw [ArtinGaloisProofs.FlickerIntegralFold.whittaker_unipotent_mul₆ hW (ArtinGaloisProofs.SplitUnfoldingJoin.unitriangularUnit Q b) g (ArtinGaloisProofs.SplitUnfoldingJoin.blockTriangular_unitriangular Q b) (ArtinGaloisProofs.SplitUnfoldingJoin.uT_apply_diag_eq_one Q b)]
  simp only [ArtinGaloisProofs.SplitUnfoldingJoin.val_unitriangularUnit, ArtinGaloisProofs.SplitUnfoldingJoin.sum_superdiagonal_uT, QS.splitUnipotentCharacter]

theorem L_eq (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x r}
    {W₁ W₂ : Q.x.G r → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ) (w : Ω Q r) :
    SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (fun _ => True) w = gL Q n r Φ W₁ W₂ s (RegroupCoords Q r w) := by
  have h₁ : (Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1).det ≠ 0 := by rw [det_unitriangular_mul_iwasawaMatrix]; exact det_Am_ne _ _
  have h₂ : (Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1).det ≠ 0 := by rw [det_unitriangular_mul_iwasawaMatrix]; exact det_Am_ne _ _
  have c₁ : GeneralLinearGroup.mkOfDetNeZero (Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1) h₁ =
      ArtinGaloisProofs.SplitUnfoldingJoin.unitriangularUnit Q w.1.2 * gA Q.D w.1.1 := Units.ext rfl
  have c₂ : GeneralLinearGroup.mkOfDetNeZero (Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1) h₂ =
      ArtinGaloisProofs.SplitUnfoldingJoin.unitriangularUnit Q w.2.2 * gA Q.D w.2.1 := Units.ext rfl
  have e : ‖(Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1).det‖ * ‖(Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1).det‖ = ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1) := by
    rw [det_unitriangular_mul_iwasawaMatrix, det_unitriangular_mul_iwasawaMatrix]; rfl
  have eH : SliceIntegratedIntegrand Q n r Φ (w.1.1, w.2.1) (w.1.2, w.2.2) = (∫ y, Φ ((upperLeftBlockEmbed n (Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1) *
      Q.splitLocalYElement n r y.1.1 y.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n (Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1) * Q.splitLocalYElement n r 0 y.2)) *
      conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r y.1.1 y.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 y.2) ∂Q.SplitSliceProductMeasure n r) *
      (conj (Q.splitUnipotentCharacter w.1.2) * Q.splitUnipotentCharacter w.2.2) := by
    unfold SliceIntegratedIntegrand QS.SplitUnfoldingIntegrand
    rw [← integral_mul_const]
    congr 1
    funext y
    ring
  unfold SplitUnfoldingIntegrand₂ ev
  simp only [dif_pos h₁, dif_pos h₂, if_true]
  rw [c₁, c₂]
  unfold gL Kf RegroupCoords
  rw [eH]
  rw [ArtinGaloisProofs.SplitUnfoldingJoin.whittaker_unitriangular_mul Q hW₁, whittaker_unitriangularUnit_mul Q hW₂]
  unfold QS.SplitSliceIntegral
  simp only [Units.val_mul, ArtinGaloisProofs.SplitUnfoldingJoin.val_unitriangularUnit]
  rw [show (gA Q.D w.1.1).val = IwasawaMatrix Q.D w.1.1 from rfl, show (gA Q.D w.2.1).val = IwasawaMatrix Q.D w.2.1 from rfl, e,
    ev_iwasawaMatrix, ev_iwasawaMatrix]
  unfold ρc SplitSliceProductMeasure
  ring


def Req (Q : QS G) (r : ℕ) : Ω Q r ≃ᵐ (IwasawaIndex Q.x r × IwasawaIndex Q.x r) × (BB Q r × BB Q r) :=
  (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)))).trans
    MeasurableEquiv.prodAssoc.symm

theorem Req_apply (Q : QS G) (r : ℕ) (w : Ω Q r) : Req Q r w = RegroupCoords Q r w := rfl

theorem Req_mp (Q : QS G) (r : ℕ) (hK : IsCompactMeasureNormalized Q.D) :
    MeasurePreserving (Req Q r) (μΩ Q r) (((νI Q.D r).prod (νI Q.D r)).prod ((β Q r).prod (β Q r))) := by
  have := isFiniteMeasure_maximalCompactMeasure Q hK r
  have := sFinite_unitriangularMeasure Q r
  have : SFinite (νI Q.D r) := sFiniteIwasawaMeasure Q.D r
  unfold Req μΩ
  simp only [MeasurableEquiv.coe_trans]
  refine (measurePreserving_prodAssoc _ _ _).symm _ |>.comp ?_
  refine MeasurePreserving.comp ?_ (measurePreserving_prodAssoc _ _ _)
  refine (MeasurePreserving.id _).prod ?_
  refine (measurePreserving_prodAssoc _ _ _).comp ?_
  refine MeasurePreserving.comp ?_ ((measurePreserving_prodAssoc _ _ _).symm _)
  exact (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)


theorem gA_eq_ptG {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (i : IwasawaIndex x r) : gA D i = ArtinGaloisProofs.SplitLatticeFubini.ptG D i.1 i.2 := Units.ext rfl

theorem sFinite_splitSliceProductMeasure (Q : QS G) (n r : ℕ) : SFinite (Q.SplitSliceProductMeasure n r) := by
  have h1 : SigmaFinite Q.D.dx := inferInstance
  have := ArtinGaloisProofs.a5x_xs2.isAddHaarMeasure_qmeas Q
  have h2 : SigmaFinite Q.splitQuotientMeasure := inferInstance
  unfold QS.SplitSliceProductMeasure
  infer_instance

theorem gL_meas (Q : QS G) (n r : ℕ) (hr : r ≤ n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s) {W₁ W₂ : Q.x.G r → ℂ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (s : ℂ) :
    Measurable (gL Q n r Φ W₁ W₂ s) := by
  let _ : MeasurableSpace (RamanujanSelberg.KO Q.x.v r) :=
    LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x r
  refine glue (gL Q n r Φ W₁ W₂ s) fun m => ?_
  have : BorelSpace Q.x.K := ⟨rfl⟩
  have : SecondCountableTopology Q.x.K := inferInstance
  have : BorelSpace (BB Q r) := Pi.borelSpace
  have : BorelSpace (BB Q r × BB Q r) := Prod.borelSpace
  have : BorelSpace (QL.InertMiddleCoordinates n r → Q.x.K) := Pi.borelSpace
  have : BorelSpace (QL.OffBlockIndex n r → Q.x.K) := Pi.borelSpace
  have : BorelSpace ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) := Prod.borelSpace
  have : BorelSpace (SliceCoordinateSpace n r Q) := Prod.borelSpace
  have := maximalCompact_borelSpace (x := Q.x) r
  have : SecondCountableTopology (RamanujanSelberg.KO Q.x.v r) := inferInstance
  have : BorelSpace (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) := Prod.borelSpace
  have : BorelSpace ((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) := Prod.borelSpace
  have : BorelSpace (((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) × SliceCoordinateSpace n r Q) := Prod.borelSpace
  have := sFinite_splitSliceProductMeasure Q n r
  show Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
    Kf Q n r W₁ W₂ s (((m.1, y.1.1) : IwasawaIndex Q.x r), ((m.2, y.1.2) : IwasawaIndex Q.x r)) *
      SliceIntegratedIntegrand Q n r Φ (((m.1, y.1.1) : IwasawaIndex Q.x r), ((m.2, y.1.2) : IwasawaIndex Q.x r)) y.2
  have hA₁' : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ArtinGaloisProofs.SplitLatticeFubini.pt Q.D m.1 y.1.1 := (ArtinGaloisProofs.SplitLatticeFubini.pt_cont Q.D m.1).comp (continuous_fst.comp continuous_fst)
  have hA₂' : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ArtinGaloisProofs.SplitLatticeFubini.pt Q.D m.2 y.1.2 := (ArtinGaloisProofs.SplitLatticeFubini.pt_cont Q.D m.2).comp (continuous_snd.comp continuous_fst)
  have hA₁ : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r) := hA₁'
  have hA₂ : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r) := hA₂'
  have hee : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ee (IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r)) (IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r)) :=
    hA₁.matrix_det.norm.mul hA₂.matrix_det.norm
  have hw₁ : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ev W₁ (IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r)) := by
    have e1 : (fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) => ev W₁ (IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r))) =
        fun y => W₁ (ArtinGaloisProofs.SplitLatticeFubini.ptG Q.D m.1 y.1.1) := funext fun y => ev_iwasawaMatrix_mk Q.D W₁ m.1 y.1.1
    rw [e1]
    exact hW₁.comp ((ArtinGaloisProofs.SplitLatticeFubini.continuous_iwasawaPointUnit Q.D m.1).comp (continuous_fst.comp continuous_fst))
  have hw₂ : Continuous fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ev W₂ (IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r)) := by
    have e1 : (fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) => ev W₂ (IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r))) =
        fun y => W₂ (ArtinGaloisProofs.SplitLatticeFubini.ptG Q.D m.2 y.1.2) := funext fun y => ev_iwasawaMatrix_mk Q.D W₂ m.2 y.1.2
    rw [e1]
    exact hW₂.comp ((ArtinGaloisProofs.SplitLatticeFubini.continuous_iwasawaPointUnit Q.D m.2).comp (continuous_snd.comp continuous_fst))
  have hdl : Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      dl ((m.1, y.1.1) : IwasawaIndex Q.x r) * dl ((m.2, y.1.2) : IwasawaIndex Q.x r) := by
    have e : (fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
        dl ((m.1, y.1.1) : IwasawaIndex Q.x r) * dl ((m.2, y.1.2) : IwasawaIndex Q.x r)) =
        fun _ => ArtinGaloisProofs.SplitLatticeFubini.wt Q.x m.1 * ArtinGaloisProofs.SplitLatticeFubini.wt Q.x m.2 := rfl
    rw [e]; exact measurable_const
  have hc : Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ((ee (IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r)) (IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hee.measurable
  have hK : Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      Kf Q n r W₁ W₂ s (((m.1, y.1.1) : IwasawaIndex Q.x r), ((m.2, y.1.2) : IwasawaIndex Q.x r)) :=
    (hdl.mul ((hc.pow_const _).mul (hc.pow_const _))).mul (hw₁.measurable.mul hw₂.measurable)
  have hc1 : Continuous fun q : ((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) × SliceCoordinateSpace n r Q =>
      IwasawaMatrix Q.D ((m.1, q.1.1.1) : IwasawaIndex Q.x r) := hA₁.comp continuous_fst
  have hc2 : Continuous fun q : ((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) × SliceCoordinateSpace n r Q =>
      IwasawaMatrix Q.D ((m.2, q.1.1.2) : IwasawaIndex Q.x r) := hA₂.comp continuous_fst
  have hb : Continuous fun q : ((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) × SliceCoordinateSpace n r Q => q.1.2 :=
    continuous_snd.comp continuous_fst
  have hy : Continuous fun q : ((RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r)) × SliceCoordinateSpace n r Q => q.2 :=
    continuous_snd
  have hHc := continuous_HHI_comp Q hr Φ hV hc1 hc2 hb hy (fun _ => det_Am_ne _ _) (fun _ => det_Am_ne _ _)
  have hH : Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      SliceIntegratedIntegrand Q n r Φ (((m.1, y.1.1) : IwasawaIndex Q.x r), ((m.2, y.1.2) : IwasawaIndex Q.x r)) y.2 := by
    show Measurable fun y : (RamanujanSelberg.KO Q.x.v r × RamanujanSelberg.KO Q.x.v r) × (BB Q r × BB Q r) =>
      ∫ t, Q.SplitUnfoldingIntegrand n r Φ (IwasawaMatrix Q.D ((m.1, y.1.1) : IwasawaIndex Q.x r)) (IwasawaMatrix Q.D ((m.2, y.1.2) : IwasawaIndex Q.x r)) y.2 t ∂Q.SplitSliceProductMeasure n r
    exact hHc.measurable.stronglyMeasurable.integral_prod_right'.measurable
  exact hK.mul hH

end ArtinGaloisProofs.SplitUnfoldingIwasawa
