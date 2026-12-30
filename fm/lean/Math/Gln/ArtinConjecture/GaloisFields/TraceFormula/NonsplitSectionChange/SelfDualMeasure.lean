import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Coordinates
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

instance isAddHaarMeasure_ext_dx : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
instance isAddHaarMeasure_base_dx : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar

def quadraticCoordAddEquiv : (Fin 2 → Q.y.K) ≃+ Q.x.K := { (quadraticCoordHomeomorph Q).toEquiv with map_add' := iota_add Q }

theorem measurableEmbedding_iota : MeasurableEmbedding (iota Q) := (quadraticCoordHomeomorph Q).toMeasurableEquiv.measurableEmbedding

theorem isAddHaarMeasure_map_iota : ((Measure.pi fun _ : Fin 2 => Q.Dy.dx).map (iota Q)).IsAddHaarMeasure :=
  (quadraticCoordAddEquiv Q).isAddHaarMeasure_map _ (iota_cont Q) (quadraticCoordHomeomorph Q).symm.continuous

theorem iota_symm_zero : (quadraticCoordHomeomorph Q).symm 0 = 0 := by
  have h : iota Q 0 = 0 := by simp [iota]
  rw [← h]; exact (quadraticCoordHomeomorph Q).symm_apply_apply 0

theorem int_fin1 (H : Q.x.K → ℂ) : ∫ a : Fin 1 → Q.x.K, H (a 0) ∂(Measure.pi fun _ => Q.Dx.dx) = ∫ z, H z ∂Q.Dx.dx :=
  (measurePreserving_funUnique Q.Dx.dx (Fin 1)).integral_comp' H

def finTwoSwapMeasurableEquiv : (Fin 2 → Q.y.K) ≃ᵐ (Fin 2 → Q.y.K) :=
  (MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm).trans MeasurableEquiv.finTwoArrow.symm

theorem finTwoSwapMeasurableEquiv_apply (u : Fin 2 → Q.y.K) : finTwoSwapMeasurableEquiv Q u = ![u 1, u 0] := rfl

theorem swap_mp : MeasurePreserving (finTwoSwapMeasurableEquiv Q) (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.Dy.dx) :=
  (measurePreserving_finTwoArrow Q.Dy.dx).symm.comp
    ((Measure.measurePreserving_swap).comp (measurePreserving_finTwoArrow Q.Dy.dx))

theorem map_iota : (Measure.pi fun _ : Fin 2 => Q.Dy.dx).map (iota Q) = Q.Dx.dx := by
  have := isAddHaarMeasure_map_iota Q
  obtain ⟨c, hc0, hc⟩ := SymplecticTransfer.addHaar_eq_smul ((Measure.pi fun _ : Fin 2 => Q.Dy.dx).map (iota Q)) Q.Dx.dx
  suffices h1 : c = 1 by rw [hc, h1, one_smul]
  set μ2 := Measure.pi fun _ : Fin 2 => Q.Dy.dx with hμ2
  have cne : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0
  have tr : ∀ h : Q.x.K → ℂ, ∫ z, h z ∂Q.Dx.dx = ((c : ℝ) : ℂ)⁻¹ * ∫ v, h (iota Q v) ∂μ2 := fun h => by
    rw [← (measurableEmbedding_iota Q).integral_map, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ cne, one_mul]
  set B : Set (Fin 2 → Q.y.K) := {v | ∀ i, ‖v i‖ ≤ 1} with hB
  have hBc : IsClopen B := by
    have : B = ⋂ i, (fun v : Fin 2 → Q.y.K => v i) ⁻¹' {a | ‖a‖ ≤ 1} := by ext v; simp [B]
    rw [this]
    exact isClopen_iInter_of_finite fun i => (SymplecticTransfer.isClopen_ball _ 1 one_ne_zero).preimage (continuous_apply i)
  have hBk : IsCompact B := by
    have : B = Set.univ.pi fun _ => {a : Q.y.K | ‖a‖ ≤ 1} := by ext v; simp [B]
    rw [this]
    exact isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int _
  set f : (Fin 2 → Q.y.K) → ℂ := B.indicator 1 with hf
  have f_lc : IsLocallyConstant f := by
    have := (LocallyConstant.indicator (LocallyConstant.const (Fin 2 → Q.y.K) (1 : ℂ)) hBc).isLocallyConstant
    exact this
  have f_cs : HasCompactSupport f := HasCompactSupport.intro hBk fun v hv => Set.indicator_of_notMem hv _
  have f0 : f 0 = 1 := Set.indicator_of_mem (by simp [B]) _
  set H : (Fin 1 → Q.x.K) ≃ₜ (Fin 2 → Q.y.K) := (Homeomorph.funUnique (Fin 1) Q.x.K).trans (quadraticCoordHomeomorph Q).symm with hH
  set g : (Fin 1 → Q.x.K) → ℂ := f ∘ H with hg
  have g_lc : IsLocallyConstant g := f_lc.comp_continuous H.continuous
  have g_cs : HasCompactSupport g := f_cs.comp_homeomorph H
  have gH : ∀ z : Q.x.K, g (fun _ => z) = f ((quadraticCoordHomeomorph Q).symm z) := fun z => rfl
  have hx : ∀ u : Fin 2 → Q.y.K, LocalCorrespondence.hat Q.Dx g (fun _ => iota Q u) =
      ((c : ℝ) : ℂ)⁻¹ * LocalCorrespondence.hat Q.Dy f (finTwoSwapMeasurableEquiv Q u) := by
    intro u
    have e1 : LocalCorrespondence.hat Q.Dx g (fun _ => iota Q u) =
        ∫ z, f ((quadraticCoordHomeomorph Q).symm z) * (Q.Dx.ψ (z * iota Q u) : ℂ) ∂Q.Dx.dx := by
      rw [← int_fin1]
      simp only [LocalCorrespondence.hat]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      have ha : a = fun _ => a 0 := funext fun i => by rw [Subsingleton.elim i 0]
      simp only [dotProduct, Fin.sum_univ_one]
      rw [ha]
      rfl
    rw [e1, tr]
    congr 1
    simp only [LocalCorrespondence.hat]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have : (quadraticCoordHomeomorph Q).symm (iota Q v) = v := (quadraticCoordHomeomorph Q).symm_apply_apply v
    show f ((quadraticCoordHomeomorph Q).symm (iota Q v)) * (Q.Dx.ψ (iota Q v * iota Q u) : ℂ) = f v * (Q.Dy.ψ (v ⬝ᵥ finTwoSwapMeasurableEquiv Q u) : ℂ)
    rw [this, psi_iota]
    simp only [dotProduct, Fin.sum_univ_two, finTwoSwapMeasurableEquiv_apply]
    rfl
  have hxx := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.hat_hat Q.Dx g_lc g_cs 0
  rw [neg_zero] at hxx
  have g0 : g 0 = 1 := by
    show f ((quadraticCoordHomeomorph Q).symm ((0 : Fin 1 → Q.x.K) 0)) = 1
    rw [Pi.zero_apply, iota_symm_zero, f0]
  rw [g0] at hxx
  have e2 : LocalCorrespondence.hat Q.Dx (LocalCorrespondence.hat Q.Dx g) 0 = ∫ z, LocalCorrespondence.hat Q.Dx g (fun _ => z) ∂Q.Dx.dx := by
    rw [← int_fin1 Q (fun z => LocalCorrespondence.hat Q.Dx g (fun _ => z))]
    show ∫ a, LocalCorrespondence.hat Q.Dx g a * (Q.Dx.ψ (a ⬝ᵥ 0) : ℂ) ∂_ = _
    simp only [dotProduct_zero, AddChar.map_zero_eq_one]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    have ha : (fun _ => a 0) = a := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [ha]
    simp
  have e2' : ∫ v, LocalCorrespondence.hat Q.Dx g (fun _ => iota Q v) ∂μ2 =
      ∫ v, ((c : ℝ) : ℂ)⁻¹ * LocalCorrespondence.hat Q.Dy f (finTwoSwapMeasurableEquiv Q v) ∂μ2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun v => hx v)
  rw [e2, tr] at hxx
  rw [e2', integral_const_mul] at hxx
  have e3 : ∫ u, LocalCorrespondence.hat Q.Dy f (finTwoSwapMeasurableEquiv Q u) ∂μ2 = 1 := by
    rw [(swap_mp Q).integral_comp' (LocalCorrespondence.hat Q.Dy f)]
    have hff := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.hat_hat Q.Dy f_lc f_cs 0
    rw [neg_zero, f0] at hff
    rw [← hff]
    show _ = ∫ a, LocalCorrespondence.hat Q.Dy f a * (Q.Dy.ψ (a ⬝ᵥ 0) : ℂ) ∂_
    simp only [dotProduct_zero, AddChar.map_zero_eq_one]
    simp
  rw [e3, mul_one] at hxx
  have hc2 : ((c : ℝ) : ℂ) * (c : ℝ) = 1 := by
    field_simp at hxx
    linear_combination -hxx
  have hr : (c : ℝ) * c = 1 := by exact_mod_cast hc2
  have hpos : (0 : ℝ) ≤ c := c.2
  have : (c : ℝ) = 1 := by nlinarith
  exact_mod_cast this

end ArtinGaloisProofs.QuadraticExtensionCoordinates
