import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.PeterssonPositivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonPositivity.Positivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem norm_le_of_int {w : RamanujanSelberg.Pl k} {a : w.adicCompletion k} (h : a ∈ w.adicCompletionIntegers k) : ‖a‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).mpr ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h)

theorem det_one_of_int {w : RamanujanSelberg.Pl k} {N : ℕ} (x : GL (Fin N) (w.adicCompletion k))
    (h1 : ∀ i j, ‖x.val i j‖ ≤ 1) (h2 : ∀ i j, ‖(x⁻¹).val i j‖ ≤ 1) : ‖x.val.det‖ = 1 := by
  have e1 := ArtinGaloisProofs.SliceMinorEstimates.det_le_one w x.val h1
  have e2 := ArtinGaloisProofs.SliceMinorEstimates.det_le_one w (x⁻¹).val h2
  have h3 : x.val.det * (x⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  have := mul_le_mul_of_nonneg_left e2 (norm_nonneg x.val.det)
  nlinarith [norm_nonneg (x⁻¹).val.det, norm_nonneg x.val.det]

theorem hasFiniteMulSupport_localAbsDet {N : ℕ} (x : RamanujanSelberg.G k N) : Function.HasFiniteMulSupport (localAbsDet x) := by
  have h1 : ∀ᶠ w in Filter.cofinite, ∀ i j, (x.val i j).2 w ∈ w.adicCompletionIntegers k ∧
      ((x⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k := by
    simp only [Filter.eventually_all]
    intro i j
    exact (x.val i j).2.2.and ((x⁻¹).val i j).2.2
  refine (Filter.eventually_cofinite.1 h1).subset fun w hw => ?_
  intro hP
  apply hw
  show ‖(cpt w x).val.det‖ = 1
  refine det_one_of_int _ (fun i j => norm_le_of_int (hP i j).1) (fun i j => ?_)
  rw [← map_inv]
  exact norm_le_of_int (hP i j).2


theorem det_finiteComponent_map_algebraMap {N : ℕ} (c : GL (Fin N) k) (w : RamanujanSelberg.Pl k) :
    (cpt w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c)).val.det = algebraMap k (w.adicCompletion k) c.val.det := by
  rw [RingHom.map_det]
  rfl

theorem avf_rational_mul {N : ℕ} (c : GL (Fin N) k) (x : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) :
    localAbsDet (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c * x) w =
      ‖algebraMap k (w.adicCompletion k) c.val.det‖ * localAbsDet x w := by
  unfold localAbsDet
  rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul, det_finiteComponent_map_algebraMap]

theorem norm_det_infiniteComponent_map_algebraMap {N : ℕ} (c : GL (Fin N) k) (w : InfinitePlace k) :
    ‖(cI w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c)).det‖ = w c.val.det := by
  rw [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_eq_map_adeleToComplexHom]
  rw [show ((Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c).val.map (ArtinGaloisProofs.SliceMinorEstimates.adeleToComplexHom w)).det =
      ArtinGaloisProofs.SliceMinorEstimates.adeleToComplexHom w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c).val.det from (RingHom.map_det _ _).symm]
  have : (ArtinGaloisProofs.SliceMinorEstimates.adeleToComplexHom w) ((Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c).val.det) =
      extensionEmbedding w (algebraMap k w.Completion c.val.det) := by
    rw [show (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c).val.det = algebraMap k (RamanujanSelberg.Ad k) c.val.det from
      (RingHom.map_det _ _).symm]
    rfl
  rw [this]
  simp
  exact InfinitePlace.norm_embedding_eq w _

theorem fin_norm_eq (d : k) (v : RamanujanSelberg.Pl k) :
    ‖algebraMap k (v.adicCompletion k) d‖ = (FinitePlace.equivHeightOneSpectrum.symm v) d := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

theorem fin_prod_eq {d : k} (hd : d ≠ 0) :
    Function.HasFiniteMulSupport (fun v : RamanujanSelberg.Pl k => ‖algebraMap k (v.adicCompletion k) d‖) ∧
    ∏ᶠ v : RamanujanSelberg.Pl k, ‖algebraMap k (v.adicCompletion k) d‖ = ∏ᶠ w : FinitePlace k, w d := by
  have e : (fun v : RamanujanSelberg.Pl k => ‖algebraMap k (v.adicCompletion k) d‖) =
      fun v => (fun w : FinitePlace k => w d) (FinitePlace.equivHeightOneSpectrum.symm v) := funext (fin_norm_eq d)
  rw [e]
  refine ⟨?_, finprod_comp_equiv (M := ℝ) (f := fun w : FinitePlace k => w d) FinitePlace.equivHeightOneSpectrum.symm⟩
  have h := FinitePlace.hasFiniteMulSupport (K := k) hd
  exact Set.Finite.preimage (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn) h

theorem absDetRationalProductFormula_holds : AbsDetRationalProductFormula := by
  intro k _ _ N γ x hγ
  obtain ⟨c, rfl⟩ := hγ
  have hd : c.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero
  obtain ⟨hfin, hprod⟩ := fin_prod_eq hd
  unfold ab
  have e1 : (fun w => localAbsDet (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) c * x) w) =
      fun w => ‖algebraMap k (w.adicCompletion k) c.val.det‖ * localAbsDet x w := funext (avf_rational_mul c x)
  rw [e1, finprod_mul_distrib hfin (hasFiniteMulSupport_localAbsDet x), hprod]
  simp only [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_mul₂, Matrix.det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib, norm_det_infiniteComponent_map_algebraMap]
  have hpf := prod_abs_eq_one (K := k) hd
  have hm : ∀ w : InfinitePlace k, w c.val.det ^ w.mult = w c.val.det ^ 2 := fun w => by
    rw [IsTotallyComplex.mult_eq]
  simp only [hm] at hpf
  calc (∏ᶠ w : FinitePlace k, w c.val.det) * (∏ᶠ w, localAbsDet x w) *
        ((∏ w : InfinitePlace k, w c.val.det ^ 2) * ∏ w, ‖(cI w x).det‖ ^ 2)
      = ((∏ w : InfinitePlace k, w c.val.det ^ 2) * ∏ᶠ w : FinitePlace k, w c.val.det) *
        ((∏ᶠ w, localAbsDet x w) * ∏ w, ‖(cI w x).det‖ ^ 2) := by ring
    _ = (∏ᶠ w, localAbsDet x w) * ∏ w, ‖(cI w x).det‖ ^ 2 := by rw [hpf, one_mul]


theorem continuous_phiI (w : InfinitePlace k) : Continuous (ArtinGaloisProofs.SliceMinorEstimates.adeleToComplexHom w) := by
  show Continuous fun a : RamanujanSelberg.Ad k => ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (a.1 w)
  simp only [ringEquivComplexOfIsComplex_apply]
  exact (isometry_extensionEmbedding w).continuous.comp ((continuous_apply w).comp continuous_fst)

theorem inf_cont {N : ℕ} : Continuous fun x : RamanujanSelberg.G k N => ∏ w : InfinitePlace k, ‖(cI w x).det‖ ^ 2 := by
  refine continuous_finsetProd _ fun w _ => ?_
  simp only [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_eq_map_adeleToComplexHom]
  exact ((Units.continuous_val.matrix_map (continuous_phiI w)).matrix_det.norm).pow 2

def FinitelyIntegralElements (k : Fld) [NumberField k] (N : ℕ) : Set (RamanujanSelberg.G k N) :=
  {m | ∀ i j, (∀ v : RamanujanSelberg.Pl k, (m.val i j).2 v ∈ v.adicCompletionIntegers k) ∧
    ∀ v : RamanujanSelberg.Pl k, ((m⁻¹).val i j).2 v ∈ v.adicCompletionIntegers k}

theorem isOpen_Wint {N : ℕ} : IsOpen (FinitelyIntegralElements k N) := by
  have hA : IsOpen {a : FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, a.1 v ∈ v.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  have e : FinitelyIntegralElements k N = ⋂ i, ⋂ j, ((fun m : RamanujanSelberg.G k N => (m.val i j).2) ⁻¹'
      {a : FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, a.1 v ∈ v.adicCompletionIntegers k} ∩
      (fun m : RamanujanSelberg.G k N => ((m⁻¹).val i j).2) ⁻¹'
      {a : FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, a.1 v ∈ v.adicCompletionIntegers k}) := by
    ext m
    simp only [FinitelyIntegralElements, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
    rfl
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact hA.preimage (continuous_snd.comp ((Units.continuous_val (M := Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))).matrix_elem i j))
  · exact hA.preimage (continuous_snd.comp ((Units.continuous_coe_inv (M := Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))).matrix_elem i j))

theorem avf_eq_one_of_mem_Wint {N : ℕ} {m : RamanujanSelberg.G k N} (hm : m ∈ FinitelyIntegralElements k N) (w : RamanujanSelberg.Pl k) : localAbsDet m w = 1 := by
  show ‖(cpt w m).val.det‖ = 1
  refine det_one_of_int _ (fun i j => norm_le_of_int ((hm i j).1 w)) (fun i j => ?_)
  rw [← map_inv]
  exact norm_le_of_int ((hm i j).2 w)

theorem fin_const {N : ℕ} (x0 m : RamanujanSelberg.G k N) (hm : m ∈ FinitelyIntegralElements k N) :
    ∏ᶠ w, localAbsDet (x0 * m) w = ∏ᶠ w, localAbsDet x0 w := by
  congr 1
  funext w
  show ‖(cpt w (x0 * m)).val.det‖ = ‖(cpt w x0).val.det‖
  rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]
  have := avf_eq_one_of_mem_Wint hm w
  unfold localAbsDet at this
  rw [this, mul_one]

theorem fin_cont {N : ℕ} : Continuous fun x : RamanujanSelberg.G k N => ∏ᶠ w, localAbsDet x w := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have hV : IsOpen ((fun x => x0⁻¹ * x) ⁻¹' FinitelyIntegralElements k N) := isOpen_Wint.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : RamanujanSelberg.G k N) ∈ FinitelyIntegralElements k N := fun i j => by
    refine ⟨fun v => ?_, fun v => ?_⟩ <;> simp only [inv_one, Units.val_one] <;>
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> first | exact one_mem _ | exact zero_mem _
  have hx0 : x0 ∈ (fun x => x0⁻¹ * x) ⁻¹' FinitelyIntegralElements k N := by simpa using h1
  refine (continuousAt_const (y := ∏ᶠ w, localAbsDet x0 w)).congr ?_
  filter_upwards [hV.mem_nhds hx0] with x hx
  have := fin_const x0 (x0⁻¹ * x) hx
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem abOpen_holds : AbOpen := by
  intro k _ _ N
  have hc : Continuous fun x : RamanujanSelberg.G k N => ab x := fin_cont.mul inf_cont
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

end ArtinGaloisProofs.MeanTestArchimedean
