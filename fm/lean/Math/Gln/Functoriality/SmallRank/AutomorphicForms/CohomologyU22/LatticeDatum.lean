import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.AdelicUnitaryGroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ProductAtInfinity
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev sn : AdeleRingProduct E →+* AutomorphicRepresentationsGL.FiniteAdeles₄ E := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem adelicMatrix_ext₃ {X Y : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) (AdeleRingProduct E)} (h1 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h2 : X.map sn = Y.map sn) : X = Y :=
  Matrix.ext fun a b => LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => by simpa using congrArg (· a b) (h1 w))
    (by simpa using congrArg (· a b) h2)
def adelicMatrixOfComponents₂ (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ) (y : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℝ) a b, fun w => x w a b), y a b)
theorem adelicMatrixOfComponents_map_complex₂ (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ) (y : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w) :
    (adelicMatrixOfComponents₂ x y).map (eC w) = x w := by ext a b; simp [adelicMatrixOfComponents₂, eC]
theorem adelicMatrixOfComponents_map_finite₂ (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ) (y : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (adelicMatrixOfComponents₂ x y).map sn = y := by ext a b; simp [adelicMatrixOfComponents₂]
theorem finitePart_star₂ (x : AdeleRingProduct E) : sn (star x) = star (sn x) := rfl
theorem mix_mem (p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) × UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    adelicMatrixOfComponents₂ (fun w => (p.1 w).1.val) p.2.1.val * EvenFormMatrix 2 (AdeleRingProduct E) * (adelicMatrixOfComponents₂ (fun w => (p.1 w).1.val) p.2.1.val)ᴴ = EvenFormMatrix 2 (AdeleRingProduct E) := by
  refine adelicMatrix_ext₃ (fun w => ?_) ?_
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (UnitaryLift.eC_map_star w), adelicMatrixOfComponents_map_complex₂, UnitaryLift.evenFormMatrix_map]; exact (p.1 w).2
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ finitePart_star₂, adelicMatrixOfComponents_map_finite₂, UnitaryLift.evenFormMatrix_map]; exact p.2.2
def adelicUnitaryOfComponents : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) × UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) :=
  MonoidHom.mk' (fun p => UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (adelicMatrixOfComponents₂ (fun w => (p.1 w).1.val) p.2.1.val) (mix_mem p)) fun a b =>
    Subtype.ext (Units.ext (adelicMatrix_ext₃ (fun w => by
      show (adelicMatrixOfComponents₂ _ _).map (eC w) = (adelicMatrixOfComponents₂ _ _ * adelicMatrixOfComponents₂ _ _).map (eC w)
      rw [Matrix.map_mul, adelicMatrixOfComponents_map_complex₂, adelicMatrixOfComponents_map_complex₂, adelicMatrixOfComponents_map_complex₂]; rfl) (by
      show (adelicMatrixOfComponents₂ _ _).map sn = (adelicMatrixOfComponents₂ _ _ * adelicMatrixOfComponents₂ _ _).map sn
      rw [Matrix.map_mul, adelicMatrixOfComponents_map_finite₂, adelicMatrixOfComponents_map_finite₂, adelicMatrixOfComponents_map_finite₂]; rfl)))
def pCh (w : AutomorphicRepresentationsGL.CP E) : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) →* UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ) := UnitaryLift.mapH (eC w) (UnitaryLift.eC_map_star w)
def pFh : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) →* UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := UnitaryLift.mapH sn finitePart_star₂
theorem mat_pCh (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) : (pCh w g).1.val = (UnitaryLift.mat g).map (eC w) := rfl
theorem mat_pFh (g : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) : (pFh g).1.val = (UnitaryLift.mat g).map sn := rfl
theorem pCh_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (pCh (E := E) w) :=
  UnitaryLift.continuous_unitaryGroupMap (UnitaryLift.eC_map_star w) (UnitaryLift.evenFormMatrix_map _) (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)
theorem pFh_cont : Continuous (pFh (E := E)) := UnitaryLift.continuous_unitaryGroupMap finitePart_star₂ (UnitaryLift.evenFormMatrix_map _) continuous_snd
theorem continuous_adelicUnitaryOfComponents : Continuous (adelicUnitaryOfComponents (E := E)) := by
  refine UnitaryWhittaker.continuous_unitaryGroup_of_continuous_mat UnitaryWhittaker.SH_mul_self ?_
  show Continuous fun p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) × UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => adelicMatrixOfComponents₂ (fun w => (p.1 w).1.val) p.2.1.val
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) × UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
    (((fun _ => (1 : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℝ) a b, fun w => (p.1 w).1.val a b), p.2.1.val a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (continuous_pi fun w =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst))).matrix_elem a b))).prodMk
      ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)).matrix_elem a b)
def eHs : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) ≃ₜ* (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) × UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  toFun h := (fun w => pCh w h, pFh h)
  invFun := adelicUnitaryOfComponents
  left_inv h := Subtype.ext (Units.ext (adelicMatrix_ext₃ (fun w => adelicMatrixOfComponents_map_complex₂ _ _ w) (adelicMatrixOfComponents_map_finite₂ _ _)))
  right_inv p := Prod.ext (funext fun w => Subtype.ext (Units.ext (adelicMatrixOfComponents_map_complex₂ _ _ w)))
    (Subtype.ext (Units.ext (adelicMatrixOfComponents_map_finite₂ _ _)))
  map_mul' a b := Prod.ext (funext fun w => map_mul (pCh w) a b) (map_mul pFh a b)
  continuous_toFun := (continuous_pi fun w => pCh_cont w).prodMk pFh_cont
  continuous_invFun := continuous_adelicUnitaryOfComponents
def rx4 : GL (EvenUnitaryIndex 2) ℂ ≃ₜ* GL (Fin 4) ℂ where
  toEquiv := (Units.mapEquiv (R4 ℂ).toMulEquiv).toEquiv
  map_mul' := map_mul (Units.mapEquiv (R4 ℂ).toMulEquiv)
  continuous_toFun := Continuous.units_map (R4 ℂ).toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ => x.submatrix ArithmeticGroupCohomology.ix4.symm ArithmeticGroupCohomology.ix4.symm
    exact continuous_id.matrix_submatrix _ _)
  continuous_invFun := Continuous.units_map (R4 ℂ).symm.toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (Fin 4) (Fin 4) ℂ => x.submatrix ArithmeticGroupCohomology.ix4 ArithmeticGroupCohomology.ix4
    exact continuous_id.matrix_submatrix _ _)
theorem cm_iff {S : Matrix (Fin 4) (Fin 4) ℂ} (hS : S = cF * R4 ℂ (EvenFormMatrix 2 ℂ) * cF) (g : GL (EvenUnitaryIndex 2) ℂ) :
    g ∈ UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ) ↔ (rx4.trans (LatticeDatumSpectrum.adT cFU)) g ∈ UnitaryWhittaker.UC S := by
  have hv : ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).val = cF * R4 ℂ g.val * cF := rfl
  have key : (cF * R4 ℂ g.val * cF) * S * (cF * R4 ℂ g.val * cF)ᴴ = cF * R4 ℂ (g.val * EvenFormMatrix 2 ℂ * g.valᴴ) * cF := by
    rw [hS, conjTranspose_mul, conjTranspose_mul, diagonalizerFour_conjTranspose, reindexFour_conjTranspose, map_mul, map_mul]
    simp only [Matrix.mul_assoc, cc]
  show g.val * EvenFormMatrix 2 ℂ * g.valᴴ = EvenFormMatrix 2 ℂ ↔ ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).val * S * ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).valᴴ = S
  rw [hv, key]
  constructor
  · intro h; rw [h, hS]
  · intro h
    rw [hS] at h
    have h3 := congrArg (fun X => cF * X * cF) h
    simp only [Matrix.mul_assoc, cc, diagonalizerFour_mul_self, Matrix.mul_one] at h3
    exact (R4 ℂ).injective (by rw [Matrix.mul_assoc]; exact h3)
def cMh (i : (archimedeanDataTwoTwo E).I) : UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ) ≃ₜ* UnitaryWhittaker.UC ((archimedeanDataTwoTwo E).S i) := LatticeDatumSpectrum.res (rx4.trans (LatticeDatumSpectrum.adT cFU)) (cm_iff (archimedeanDataTwoTwo_S i))
theorem cMh_val (i : (archimedeanDataTwoTwo E).I) (x : UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) : (cMh i x).1.val = cF * R4 ℂ x.1.val * cF := rfl
def qIh : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix 2 ℂ)) ≃ₜ* (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct where
  toFun x i := cMh i (x i)
  invFun y w := (cMh w).symm (y w)
  left_inv x := funext fun w => by simp
  right_inv y := funext fun i => by simp
  map_mul' x y := funext fun i => map_mul (cMh i) _ _
  continuous_toFun := continuous_pi fun i => (cMh i).continuous.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun w => (cMh w).symm.continuous.comp (continuous_apply _)
def eUh : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) ≃ₜ* (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E) := eHs.trans (AdelicUnitarySplitting.pc qIh eGF.symm)
theorem eUh_fst (x : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) (i : (archimedeanDataTwoTwo E).I) : (eUh x).1 i = cMh i (pCh i x) := rfl
theorem eUh_snd (x : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) : (eUh x).2 = eGF.symm (pFh x) := rfl
instance instAdelicGroupStructure : LG (UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) := {}
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC φK)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
open UnitaryWhittaker UnitaryBaseChange.LatticeDatumSpectrum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section lat
variable (hM : StMeas (unitaryDatumH E 2)) (hDc : StDec (unitaryDatumH E 2))
variable (E) in
abbrev μH : Measure (UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) := Measure.haar
include hM in
theorem fdEx : ∃ D, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU (EvenFormMatrix 2 (AdeleRingProduct E))) D (μH E) := (hM.2.2.2.1 _ inferInstance).2.1
def UnitaryFundamentalDomain₂ : Set (UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) := (fdEx hM).choose
theorem isFundamentalDomain_unitaryFundamentalDomain : SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU (EvenFormMatrix 2 (AdeleRingProduct E))) (UnitaryFundamentalDomain₂ hM) (μH E) := (fdEx hM).choose_spec
include hM in
theorem rinv : (μH E).IsMulRightInvariant := (hM.2.2.2.1 _ inferInstance).1
include hM in
theorem haarMeasure_unimodular : IsTwoSidedHaarMeasure (μH E) := by
  have := rinv hM
  exact unimodularHaar_of_isMulRightInvariant _
theorem measure_fundamentalDomain_lt_top₃ : μH E (UnitaryFundamentalDomain₂ hM) < ⊤ := (hM.2.2.2.1 _ inferInstance).2.2 _ (isFundamentalDomain_unitaryFundamentalDomain hM)
include hDc in
theorem smoother : LocalHarmonicAnalysis.Smoother (ΓU (EvenFormMatrix 2 (AdeleRingProduct E))) (unitaryDatumH E 2).𝒩 (μH E) (UnitaryFundamentalDomain₂ hM) :=
  ((hDc _ inferInstance).2.2.2 _ (isFundamentalDomain_unitaryFundamentalDomain hM)).1
theorem closedN : ∀ U ∈ (unitaryDatumH E 2).𝒩, IsClosed (U : Set (UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E))) := by
  rintro _ ⟨j, -, -, rfl⟩
  exact UnitaryLift.isClosed_unitaryUnipotentRadical _
variable [LG (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E))]
def gH : Glob (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E)) :=
  have uh := haarMeasure_unimodular hM
  have cn : Countable (ΓU (EvenFormMatrix 2 (AdeleRingProduct E))) := hM.2.1
  have sp := split_meas (eUh (E := E)) (μH E)
  { H := UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)
    Γ := ΓU (EvenFormMatrix 2 (AdeleRingProduct E))
    μ := μH E
    D := UnitaryFundamentalDomain₂ hM
    𝒩 := (unitaryDatumH E 2).𝒩
    hD := isFundamentalDomain_unitaryFundamentalDomain hM
    vol := measure_fundamentalDomain_lt_top₃ hM
    disc := hM.2.2.1
    closed := closedN
    e := eUh
    μG := sp.choose
    μf := sp.choose_spec.choose
    hG := sp.choose_spec.choose_spec.1
    hf := sp.choose_spec.choose_spec.2.1
    prod := sp.choose_spec.choose_spec.2.2
    θ := ContinuousMulEquiv.refl _
    aut := ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    θθ := fun _ => rfl
    compactApproximateIdentity₂ := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother _ (isFundamentalDomain_unitaryFundamentalDomain hM) hM.2.2.1 (measure_fundamentalDomain_lt_top₃ hM) (smoother hM hDc) }
end lat
def rationalToAdelicUnitary : UnitaryLift.EvenUnitaryGroup 2 E →* UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) := UnitaryLift.mapH (φK E) UnitaryLift.φK_star
theorem ΓH_mem (g : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) : g ∈ ΓU (EvenFormMatrix 2 (AdeleRingProduct E)) ↔ ∃ b : UnitaryLift.EvenUnitaryGroup 2 E, g = rationalToAdelicUnitary b := by
  rw [UnitaryWhittaker.mem_ΓU]
  constructor
  · rintro ⟨γ, hγ⟩
    have hu : γ ∈ UnitaryLift.UG (EvenFormMatrix 2 E) := by
      show γ.val * EvenFormMatrix 2 E * γ.valᴴ = EvenFormMatrix 2 E
      have h : UnitaryLift.mat g * EvenFormMatrix 2 (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = EvenFormMatrix 2 (AdeleRingProduct E) := g.2
      have e : γ.val.map (φK E) = UnitaryLift.mat g := congrArg Units.val hγ
      refine Matrix.map_injective (φK E).injective ?_
      show (γ.val * EvenFormMatrix 2 E * γ.valᴴ).map (φK E) = (EvenFormMatrix 2 E).map (φK E)
      rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ UnitaryLift.φK_star, UnitaryLift.evenFormMatrix_map, e]; exact h
    exact ⟨⟨γ, hu⟩, Subtype.ext hγ.symm⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ.1, rfl⟩
theorem archComponent_rationalToAdelicUnitary (b : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E)) (i : (archimedeanDataTwoTwo E).I) : ((eUh (rationalToAdelicUnitary (eQ b))).1 i).1 = (archimedeanDataTwoTwo E).gl i b.1 := by
  refine Units.ext ?_
  rw [eUh_fst, cMh_val]
  rfl
theorem finiteComponent_rationalToAdelicUnitary (b : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E)) : (eUh (rationalToAdelicUnitary (eQ b))).2 = rationalUnitaryInclusion b := by
  rw [eUh_snd, ContinuousMulEquiv.symm_apply_eq, finiteAdelicUnitaryEquiv_rational₂]
  exact Subtype.ext (Units.ext rfl)
theorem mem_aux (x : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) : x ∈ ΓU (EvenFormMatrix 2 (AdeleRingProduct E)) ↔ ∃ b : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E),
    (∀ i, ((eUh x).1 i).1 = (archimedeanDataTwoTwo E).gl i b.1) ∧ (eUh x).2 = rationalUnitaryInclusion b := by
  rw [ΓH_mem]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨eQ.symm b, fun i => ?_, ?_⟩
    · have := archComponent_rationalToAdelicUnitary (eQ.symm b) i
      rwa [MulEquiv.apply_symm_apply] at this
    · have := finiteComponent_rationalToAdelicUnitary (eQ.symm b)
      rwa [MulEquiv.apply_symm_apply] at this
  · rintro ⟨b, h1, h2⟩
    refine ⟨eQ b, eUh.injective (Prod.ext (funext fun i => Subtype.ext ?_) ?_)⟩
    · exact (h1 i).trans (archComponent_rationalToAdelicUnitary b i).symm
    · exact h2.trans (finiteComponent_rationalToAdelicUnitary b).symm
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexOrder
open NumberField Matrix
open UnitaryBaseChange UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance loCP : LinearOrder (AutomorphicRepresentationsGL.CP E) := LinearOrder.lift' (Fintype.equivFin (AutomorphicRepresentationsGL.CP E)) (Fintype.equivFin _).injective
instance (priority := high) dCP : DecidableEq (AutomorphicRepresentationsGL.CP E) := LinearOrder.toDecidableEq
variable (E) in
abbrev iH : Type := Σₗ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF
variable (E) in
abbrev kH : Type := Σ _ : AutomorphicRepresentationsGL.CP E, IK sgF
variable (E) in
def SPi := Sym.pi (I := AutomorphicRepresentationsGL.CP E) (G := fun _ => UnitaryWhittaker.UC (Sg sgF)) (A := fun _ => ComplexFinMatrix 4) (ι := fun _ => NoncompactBasisIndex sgF)
  (κ := fun _ => IK sgF) (fun _ => unitarySymmetricSpace sgF) 1 (Or.inl rfl) fun _ => rfl
theorem mem_productLieAlgebra_iff (Z : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4) : Z ∈ (SPi E).g ↔ ∀ i, Z i * Sg sgF + Sg sgF * (Z i)ᴴ = 0 := by
  show Z ∈ Submodule.pi Set.univ (fun _ => gU sgF) ↔ _
  rw [Submodule.mem_pi]
  exact ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩
theorem sum_single {J : Type} [Fintype J] (c : AutomorphicRepresentationsGL.CP E → J → ℝ) (B : J → ComplexFinMatrix 4) (i : AutomorphicRepresentationsGL.CP E) :
    (∑ i', ∑ j, c i' j • (Pi.single i' (B j) : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4)) i = ∑ j, c i j • B j := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp
  · intro i' _ h
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne h.symm]
  · simp
theorem noncompactVector_apply (y : iH E → ℝ) (i : AutomorphicRepresentationsGL.CP E) : LocallySymmetricDeRham.noncompactCombination (SPi E) y i = ∑ j, y (toLex ⟨i, j⟩) • Y sgF j := by
  have e : LocallySymmetricDeRham.noncompactCombination (SPi E) y = ∑ i', ∑ j, y (toLex ⟨i', j⟩) • (Pi.single i' (Y sgF j) : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4) := by
    have e1 : ∑ p : iH E, y p • ((SPi E).Y p).1 = ∑ q : (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF), y (toLex q) • ((SPi E).Y (toLex q)).1 :=
      (Fintype.sum_equiv toLex _ _ fun _ => rfl).symm
    show ∑ p : iH E, y p • ((SPi E).Y p).1 = _
    rw [e1, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [e, sum_single]
theorem sum_smul_compactBasis_apply₂ (x : kH E → ℝ) (i : AutomorphicRepresentationsGL.CP E) :
    (∑ a, x a • ((SPi E).X a).1) i = ∑ j, x ⟨i, j⟩ • X sgF j := by
  have e : ∑ a, x a • ((SPi E).X a).1 = ∑ i', ∑ j, x ⟨i', j⟩ • (Pi.single i' (X sgF j) : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [e, sum_single]
theorem Y_H (j : NoncompactBasisIndex sgF) : (Y sgF j)ᴴ = Y sgF j := (noncompactBasis_mem sgF j).1
theorem X_H (j : IK sgF) : (X sgF j)ᴴ = -X sgF j := (compactBasis_inCompactSubalgebra sgF j).1
theorem mem_range_noncompactVector_iff_hermitian (Z : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4) : Z ∈ Set.range (LocallySymmetricDeRham.noncompactCombination (SPi E)) ↔ Z ∈ (SPi E).g ∧ ∀ i, (Z i)ᴴ = Z i := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ((SPi E).Y p).2, fun i => ?_⟩
    rw [noncompactVector_apply, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, Y_H]; simp
  · rintro ⟨hZ, hh⟩
    refine ⟨fun p => cp sgF (ofLex p).2 (Z (ofLex p).1), funext fun i => ?_⟩
    rw [noncompactVector_apply]
    have h1 := (mem_productLieAlgebra_iff Z).1 hZ i
    rw [hh i] at h1
    exact (eq_sum_noncompactBasis sgF ⟨hh i, eq_neg_of_add_eq_zero_left h1⟩).symm
theorem inCompactLieAlgebra_iff_skewHermitian (Z : AutomorphicRepresentationsGL.CP E → ComplexFinMatrix 4) : LocallySymmetricDeRham.InCompactLieAlgebra₂ (SPi E) Z ↔ Z ∈ (SPi E).g ∧ ∀ i, (Z i)ᴴ = -Z i := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ((SPi E).X p).2, fun i => ?_⟩
    rw [sum_smul_compactBasis_apply₂, conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, X_H]; simp
  · rintro ⟨hZ, hh⟩
    refine ⟨fun a => ck sgF a.2 (Z a.1), funext fun i => ?_⟩
    rw [sum_smul_compactBasis_apply₂]
    have h1 := (mem_productLieAlgebra_iff Z).1 hZ i
    rw [hh i, Matrix.mul_neg, ← sub_eq_add_neg] at h1
    exact eq_sum_compactBasis sgF ⟨hh i, sub_eq_zero.1 h1⟩
theorem inner_basis_sum_smul₂ (c : NoncompactBasisIndex sgF → ℝ) (k : NoncompactBasisIndex sgF) : ip (Y sgF k) (∑ j, c j • Y sgF j) = c k := by
  rw [traceForm_sum_right]
  simp only [traceForm_smul_right₂]
  have e : ∀ j, ip (Y sgF k) (Y sgF j) = if k = j then 1 else 0 := fun j => by
    rw [← cp_eq_ip_Y sgF (noncompactBasis_mem sgF k), noncompactCoordinate_basis]
  simp [e]
theorem tr_Y (c : NoncompactBasisIndex sgF → ℝ) : (((∑ j, c j • Y sgF j)ᴴ) * ∑ j, c j • Y sgF j).trace.re = 2 * ∑ j, c j * c j := by
  have hH : (∑ j, c j • Y sgF j)ᴴ = ∑ j, c j • Y sgF j := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, Y_H]; simp
  have h : ip (∑ j, c j • Y sgF j) (∑ j, c j • Y sgF j) = ∑ j, c j * c j := by
    have e : ∀ Z : ComplexFinMatrix 4, ip Z (∑ j, c j • Y sgF j) = ∑ j, c j * ip Z (Y sgF j) := fun Z => by
      rw [traceForm_sum_right]; simp only [traceForm_smul_right₂]
    rw [e]
    exact Finset.sum_congr rfl fun j _ => by rw [traceForm_comm₃, inner_basis_sum_smul₂]
  rw [hH]
  simp only [ip] at h
  linarith
theorem dotProduct_eq_half_sum_trace (y : iH E → ℝ) : y ⬝ᵥ y = (1 / 2) * ∑ i, ((LocallySymmetricDeRham.noncompactCombination (SPi E) y i)ᴴ * LocallySymmetricDeRham.noncompactCombination (SPi E) y i).trace.re := by
  simp only [noncompactVector_apply, tr_Y]
  rw [← Finset.mul_sum, ← mul_assoc]
  norm_num
  have e1 : ∑ p : iH E, y p * y p = ∑ q : (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF), y (toLex q) * y (toLex q) :=
    (Fintype.sum_equiv toLex _ _ fun _ => rfl).symm
  show ∑ p : iH E, y p * y p = _
  rw [e1, Fintype.sum_sigma]
theorem elementOfCoordinates_smul (t : ℝ) (y : NoncompactBasisIndex sgF → ℝ) : BlockCoordinateMatrix sgF (t • y) = t • BlockCoordinateMatrix sgF y := by
  simp only [BlockCoordinateMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem smul_mem_domain_of_mem_Icc {y : NoncompactBasisIndex sgF → ℝ} (hy : y ∈ BoundedSymmetricDomain sgF) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • y ∈ BoundedSymmetricDomain sgF := by
  have hy' : (1 - (BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y).PosDef := hy
  show (1 - (BlockCoordinateMatrix sgF (t • y))ᴴ * BlockCoordinateMatrix sgF (t • y)).PosDef
  rw [elementOfCoordinates_smul, conjTranspose_smul]
  simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : (1 : ComplexFinMatrix 4) - (t * t) • ((BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y) =
      (t * t) • (1 - (BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y) + (1 - t * t) • (1 : ComplexFinMatrix 4) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simpa using Matrix.PosDef.one
  · have h1 : 0 ≤ 1 - t * t := by nlinarith [ht.2]
    exact (hy'.smul (by positivity)).add_posSemidef (Matrix.PosSemidef.one.smul h1)
theorem product_starShaped : LocallySymmetricDeRham.IsStarShapedChart (SPi E) := fun y hy t ht => by
  have hy' : ∀ i : AutomorphicRepresentationsGL.CP E, (fun j : NoncompactBasisIndex sgF => y (toLex ⟨i, j⟩)) ∈ BoundedSymmetricDomain sgF := hy
  show ∀ i : AutomorphicRepresentationsGL.CP E, (fun j : NoncompactBasisIndex sgF => (t • y) (toLex ⟨i, j⟩)) ∈ BoundedSymmetricDomain sgF
  exact fun i => smul_mem_domain_of_mem_Icc (hy' i) ht
theorem card_noncompactIndex_eq_eight : Fintype.card (NoncompactBasisIndex sgF) = 8 := by
  have h := sum_flaggedIndexPair (R := fun a b => sgF a = 1 ∧ sgF b = -1) (M := ℕ) fun _ _ _ => 1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [h]
  have h0 : sgF 0 = 1 := rfl
  have h1 : sgF 1 = 1 := rfl
  have h2 : sgF 2 = -1 := rfl
  have h3 : sgF 3 = -1 := rfl
  have n : (1 : ℤˣ) ≠ -1 := by decide
  simp [Fin.sum_univ_four, h0, h1, h2, h3, n, n.symm]
theorem card_iH : Fintype.card (iH E) = 8 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  rw [show Fintype.card (iH E) = Fintype.card (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF) from Fintype.card_congr toLex.symm,
    Fintype.card_sigma]
  simp [card_noncompactIndex_eq_eight, mul_comm]
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC φK)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
open UnitaryWhittaker UnitaryBaseChange.LatticeDatumSpectrum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def ArchimedeanMatricesLinearMap₂ : (EvenUnitaryIndex 2 → EvenUnitaryIndex 2 → ArchimedeanCompletionProduct E) →ₗ[ℝ] ((archimedeanDataTwoTwo E).I → Matrix (Fin 4) (Fin 4) ℂ) where
  toFun := fun x i => cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF
  map_add' := fun x y => by
    funext i
    have : Matrix.of (fun a b => ((x + y) a b).2 i) = Matrix.of (fun a b => (x a b).2 i) + Matrix.of (fun a b => (y a b).2 i) := by
      ext a b; rfl
    show cF * R4 ℂ (Matrix.of fun a b => ((x + y) a b).2 i) * cF =
      cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF + cF * R4 ℂ (Matrix.of fun a b => (y a b).2 i) * cF
    rw [this, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun t x => by
    funext i
    have : R4 ℂ (Matrix.of fun a b => ((t • x) a b).2 i) = t • R4 ℂ (Matrix.of fun a b => (x a b).2 i) := by
      ext a b; rfl
    show cF * R4 ℂ (Matrix.of fun a b => ((t • x) a b).2 i) * cF = t • (cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF)
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
section smt
variable [LG (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E))] (hM : StMeas (unitaryDatumH E 2)) (hDc : StDec (unitaryDatumH E 2))
  {A' ι κ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] (S : Sym (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct A' ι κ)
theorem tensor_mem_testFunctions₂ {r : (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct → A'} (hr : Topology.IsEmbedding r) (L : (EvenUnitaryIndex 2 → EvenUnitaryIndex 2 → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E), r (eUh g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) {a : (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct → ℂ} {f : FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E) → ℂ}
    (hcs : HasCompactSupport a) (hsm : ∀ x, ∃ F : A' → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, a y = F (r y))
    (hf : IsLocallyConstantCompactSupport₂ f) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E))) [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E))]
    (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)))) :
    (fun x : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E) => a (eUh x).1 * f (eUh x).2) ∈ UnitaryWhittaker.UnitaryTestFunctions (EvenFormMatrix 2 (AdeleRingProduct E)) := by
  obtain ⟨F, hF, hF'⟩ := ext_smooth hr hcs hsm
  obtain ⟨b, hb, hb'⟩ := ext_lc lg (i := (Subtype.val : FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E) → FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)))
    hcl.isClosedEmbedding_subtypeVal hf.1 hf.2
  refine Submodule.subset_span ⟨?_, F ∘ L.toContinuousLinearMap, b ∘ eG.symm,
    hF.comp L.toContinuousLinearMap.contDiff, hb.comp_continuous eG.symm.continuous, fun g => ?_⟩
  · have h0 : HasCompactSupport fun p : (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E) => a p.1 * f p.2 :=
      HasCompactSupport.intro (hcs.isCompact.prod hf.2.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport a
        · have h2 : p.2 ∉ tsupport f := fun h2 => hp ⟨h1, h2⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    exact h0.comp_homeomorph (eUh (E := E)).toHomeomorph
  · have e1 : eG.symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1) = (eUh g).2.1 := rfl
    show _ = F (L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) * b (eG.symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1))
    rw [e1, hb', ← hL, ← hF']
theorem smooth_of_isClosed_unitary (L : (EvenUnitaryIndex 2 → EvenUnitaryIndex 2 → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E), S.r (eUh g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) (hU : UnitaryLift.Unr E) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)))
    [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E))] (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)))) :
    (gH hM hDc).SmoothedCuspFormsBounded₃ S := by
  intro a f hcs hsm hf φ hφ
  have hT := tensor_mem_testFunctions₂ S.emb L hL hcs hsm hf lg hcl
  have hφ' : φ ∈ SymplecticTransfer.C2 (ΓU (EvenFormMatrix 2 (AdeleRingProduct E))) (unitaryDatumH E 2).𝒩 (μH E) (UnitaryFundamentalDomain₂ hM) := hφ
  obtain ⟨K2, hK2, H⟩ := (hDc (μH E) inferInstance).1 _ hT
  obtain ⟨Ω, c', hΩ, hcov⟩ := tSieg E (EvenUnitaryIndex 2) _ (unitaryDatumH E 2) hU
  obtain ⟨C2, r, C20, hl2⟩ := (hDc (μH E) inferInstance).2.1 _ (isFundamentalDomain_unitaryFundamentalDomain hM) K2 hK2
  obtain ⟨C, hC⟩ := H Ω c' r 0 hΩ
  refine ⟨C * (C2 * (eLpNorm φ 2 ((μH E).restrict (UnitaryFundamentalDomain₂ hM))).toReal), fun (y : UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)) => ?_⟩
  obtain ⟨γ, hγ, t, ht⟩ := hcov y
  have aut : UnitaryWhittaker.Aut φ := ⟨hφ'.1, hφ'.2.1⟩
  have := hC φ _ (by positivity) aut (hl2 φ aut hφ'.2.2.1) hφ'.2.2.2 (γ * y) t ht
  rw [show LocalHarmonicAnalysis.CuspFormDecay.cv (μH E) (fun x => a (eUh x).1 * f (eUh x).2) φ (γ * y) =
      LocalHarmonicAnalysis.CuspFormDecay.cv (μH E) (fun x => a (eUh x).1 * f (eUh x).2) φ y by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, aut.2 γ hγ]] at this
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
  exact this
end smt
variable (E) in
def ArchimedeanSymmetricSpace₂ : Sym (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct ((archimedeanDataTwoTwo E).I → Matrix (Fin 4) (Fin 4) ℂ) (iH E) (kH E) := SPi E
theorem SA_r (x : (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct) (i : (archimedeanDataTwoTwo E).I) : (ArchimedeanSymmetricSpace₂ E).r x i = (x i).1.val := rfl
theorem SA_K (k : ∀ _ : AutomorphicRepresentationsGL.CP E, UnitaryWhittaker.UC (IndefiniteUnitarySymmetricSpace.Sg sgF)) : k ∈ (SPi E).K ↔ ∀ i, k i ∈ UnitaryWhittaker.RealUnitaryMaximalCompact (IndefiniteUnitarySymmetricSpace.Sg sgF) :=
  Sym.pi_mem_K (I := AutomorphicRepresentationsGL.CP E) (fun _ => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF) 1 (Or.inl rfl) fun _ => rfl
theorem SA_ell (k : ∀ _ : AutomorphicRepresentationsGL.CP E, UnitaryWhittaker.UC (IndefiniteUnitarySymmetricSpace.Sg sgF)) (h : ∀ i, (IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF).Ell (k i)) : (SPi E).Ell k :=
  Sym.pi_ell (I := AutomorphicRepresentationsGL.CP E) (fun _ => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF) 1 (Or.inl rfl) (fun _ => rfl) k h
section set
variable [LG (archimedeanDataTwoTwo E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E))] (hM : StMeas (unitaryDatumH E 2)) (hDc : StDec (unitaryDatumH E 2))
theorem setH : UnitarySetting (archimedeanDataTwoTwo E) (gH hM hDc) (ArchimedeanSymmetricSpace₂ E) (LocallySymmetricDeRham.trivialCoefficients (ArchimedeanSymmetricSpace₂ E)) fun _ _ => 1 where
  mem x := mem_aux x
  th := ⟨fun x => Prod.ext (by
      show _ = 1 * (ArchimedeanSymmetricSpace₂ E).θ _ * 1⁻¹
      have e : (ArchimedeanSymmetricSpace₂ E).θ (eUh x).1 = (eUh x).1 := rfl
      simp [e]
      rfl) rfl, (ArchimedeanSymmetricSpace₂ E).K.one_mem, one_mul 1⟩
  K k := (SA_K k).trans (forall_congr' fun i => (UnitaryWhittaker.mem_realUnitaryMaximalCompact (S := IndefiniteUnitarySymmetricSpace.Sg sgF) (g := k i)).trans mul_eq_one_comm)
  θ x := rfl
  ell k hk hs := SA_ell k fun i => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace_elliptic_of_separable sgF ((SA_K k).1 hk i) (hs i)
  cls i x y := rfl
  tr x := by simp [LocallySymmetricDeRham.trivialCoefficients]
end set
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem localComponent_eq_conj₂ (X : SimpleTraceFormula.GF E 4) (x : FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E)) (w : Pl E) :
    SimpleTraceFormula.cp w (eX X x.1) = SimpleTraceFormula.cp w X * ArithmeticGroupCohomology.unitaryComponent w (eGF x) * (SimpleTraceFormula.cp w X)⁻¹ := by
  have e : eX X x.1 = X * (MatrixAlgebraFrames.hU (TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x.1) * X⁻¹ := rfl
  have e2 : SimpleTraceFormula.cp w (MatrixAlgebraFrames.hU (TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x.1) = ArithmeticGroupCohomology.unitaryComponent w (eGF x) := Units.ext (by
    show (R4 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val)).map (AutomorphicRepresentationsGL.ev w) = R4 _ ((TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val).map (AutomorphicRepresentationsGL.ev w))
    rw [reindexFour_map])
  rw [e, map_mul, map_mul, map_inv, e2]
end AdelicUnitaryGroupFour
open AdelicUnitaryGroupFour in
theorem unitaryTwoTwoExists_holds : UnitaryTwoTwoExists := fun E _ _ hU => by
  obtain ⟨X, hX, hK⟩ := ex_x0 hU
  have hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E 2) := UnitaryWhittaker.tMeas' E (EvenUnitaryIndex 2) _ (UnitaryWhittaker.unitaryDatumH E 2) hU
  have hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E 2) := UnitaryWhittaker.tDec' E (EvenUnitaryIndex 2) _ (UnitaryWhittaker.unitaryDatumH E 2) hU
  obtain ⟨-, hstar, lgH, lgG, lgpH, lgpG, -⟩ := UnitaryBaseChange.soft E (MatrixWithAdjointInvolution E) 4 (archimedeanDataTwoTwo E) (by norm_num)
  haveI := lgH
  haveI := lgG
  haveI := ConjSelfDualComponents.locallyCompactGroup_archUnitary (archimedeanDataTwoTwo E)
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E))) := AdelicMatching.isClosed_unitary_of_continuous_star hstar
  exact ⟨{
    𝔅 := MatrixWithAdjointInvolution E
    A := archimedeanDataTwoTwo E
    q := mfH X hX
    ι := iH E
    κ := kH E
    S := ArchimedeanSymmetricSpace₂ E
    g := gH hM hDc
    ef := eGF
    eq := eQ
    eH := ContinuousMulEquiv.refl _
    c := cFU
    pl := Equiv.refl _
    emb := ⟨fun i => by simp [archimedeanDataTwoTwo, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding], fun i => rfl⟩
    sig := archimedeanDataTwoTwo_p
    dim := card_iH
    unitaryFiniteAdelicGroupProperty := lgpG
    x0 := hK
    qe := fun x w => localComponent_eq_conj₂ X x w
    rat := finiteAdelicUnitaryEquiv_rational₂
    set := setH hM hDc
    unitarySmoothness := smooth_of_isClosed_unitary hM hDc (ArchimedeanSymmetricSpace₂ E) ArchimedeanMatricesLinearMap₂ (fun g => funext fun i => rfl) hU lgpH hcl
    θ := fun _ => rfl
    r := fun _ _ => rfl
    memLieAlgebraIff := mem_productLieAlgebra_iff
    lie := ⟨mem_range_noncompactVector_iff_hermitian, inCompactLieAlgebra_iff_skewHermitian, ⟨1 / 2, by norm_num, dotProduct_eq_half_sum_trace⟩, product_starShaped⟩
    uc := by show cFᴴ * cF = 1; rw [diagonalizerFour_conjTranspose, diagonalizerFour_mul_self]
    lat := fun _ => Iff.rfl
    rad := fun U => ⟨fun h => ⟨U, h, rfl⟩, fun ⟨U', h, e⟩ => e ▸ h⟩
    inf := fun x i => by
      rw [show ((gH hM hDc).e x).1 i = cMh i (pCh i x) from rfl, cMh_val]
      show _ = cF * (R4 _ (UnitaryLift.mat x)).map (eC i) * cF
      rw [reindexFour_map]
      rfl
    fin := fun x => by
      show (eGF (eGF.symm (pFh x))).1.val = _
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl }⟩
end LocallySymmetricDeRham
end
end
