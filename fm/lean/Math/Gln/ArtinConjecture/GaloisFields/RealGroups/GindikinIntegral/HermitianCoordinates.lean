import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoefficientAtIdentity
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.MeasurePreservingMaps
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

abbrev Up (N : ℕ) : Type := {q : Fin N × Fin N // q.1 < q.2}

def sg (N : ℕ) : Fin N ⊕ (Up N ⊕ Up N) ≃ Fin N × Fin N where
  toFun := Sum.elim (fun a => (a, a)) (Sum.elim (fun q => q.1) (fun q => q.1.swap))
  invFun p := if h : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, h⟩)
    else if h' : p.2 < p.1 then Sum.inr (Sum.inr ⟨p.swap, h'⟩) else Sum.inl p.1
  left_inv := by
    rintro (a | q | q)
    · simp
    · simp [q.2]
    · have h1 : ¬ q.1.2 < q.1.1 := not_lt.2 q.2.le
      simp [h1, q.2]
  right_inv := by
    rintro ⟨a, b⟩
    by_cases h : a < b
    · simp [h]
    · by_cases h' : b < a
      · simp [h, h']
      · have : a = b := le_antisymm (not_lt.1 h') (not_lt.1 h)
        subst this
        simp

def ps (N : ℕ) : ((Fin N → ℝ) × (Up N → ℂ)) ≃ᵐ (Fin N → Fin N → ℝ) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      ((MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Up N)))).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.sumPiEquivProdPi fun _ : Up N ⊕ Up N => ℝ).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N ⊕ (Up N ⊕ Up N) => ℝ).symm)).trans
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sg N)).trans (MeasurableEquiv.curry (Fin N) (Fin N) ℝ))

theorem ps_mp (N : ℕ) : MeasurePreserving (ps N) := by
  have h0 : MeasurePreserving ((MeasurableEquiv.piCongrRight fun _ : Up N => Complex.measurableEquivRealProd).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Up N))) :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Up N)).comp
      (volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod)
  have h1 := (MeasurePreserving.id (volume : Measure (Fin N → ℝ))).prod h0
  have h2 := (MeasurePreserving.id (volume : Measure (Fin N → ℝ))).prod
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Up N ⊕ Up N => ℝ)
  have h3 := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin N ⊕ (Up N ⊕ Up N) => ℝ
  have h4 := volume_measurePreserving_piCongrLeft (fun _ : Fin N × Fin N => ℝ) (sg N)
  have h5 := ArtinGaloisProofs.HessenbergFourierIdentity.curry_mp (ι := Fin N) (κ := Fin N) (volume : Measure ℝ)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem ps_apply (N : ℕ) (x : (Fin N → ℝ) × (Up N → ℂ)) (a b : Fin N) : ps N x a b =
    if h : a < b then (x.2 ⟨(a, b), h⟩).re else if h' : b < a then (x.2 ⟨(b, a), h'⟩).im else x.1 a := by
  have key : ∀ k, ps N x (sg N k).1 (sg N k).2 =
      Sum.elim x.1 (Sum.elim (fun q => (x.2 q).re) (fun q => (x.2 q).im)) k := by
    intro k
    change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sg N) _ (sg N k) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases k with a | q | q <;> rfl
  by_cases h : a < b
  · rw [dif_pos h]; exact key (Sum.inr (Sum.inl ⟨(a, b), h⟩))
  · by_cases h' : b < a
    · rw [dif_neg h, dif_pos h']; exact key (Sum.inr (Sum.inr ⟨(b, a), h'⟩))
    · have : a = b := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst this
      rw [dif_neg h, dif_neg h']; exact key (Sum.inl a)

def SumDifferenceEntryMap (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun y a b := if a < b then y a b + y b a else if b < a then y b a - y a b else y a b
  map_add' y z := by
    funext a b
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r y := by
    funext a b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem hm_Mk_ps_eq_herm (N : ℕ) (x : (Fin N → ℝ) × (Up N → ℂ)) : hm (SumDifferenceEntryMap N (ps N x)) = ArtinGalois.AutZ.herm x.1 x.2 := by
  ext a b
  simp only [hm, ArtinGalois.AutZ.herm, of_apply, SumDifferenceEntryMap, LinearMap.coe_mk, AddHom.coe_mk, ps_apply]
  by_cases h : a < b
  · have h' : ¬ b < a := lt_asymm h
    simp only [h, h', dif_pos, dif_neg, if_true, if_false, not_false_eq_true]
    apply Complex.ext <;> simp
  · by_cases h' : b < a
    · simp only [h, h', dif_pos, dif_neg, if_true, if_false, not_false_eq_true]
      apply Complex.ext <;> simp <;> ring
    · have : a = b := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst this
      simp

theorem Mk_Mk (N : ℕ) (y : Fin N → Fin N → ℝ) (a b : Fin N) :
    SumDifferenceEntryMap N (SumDifferenceEntryMap N y) a b = (if a = b then 1 else 2) * y a b := by
  simp only [SumDifferenceEntryMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : a < b
  · have h' : ¬ b < a := lt_asymm h
    simp [h, h', ne_of_lt h]; ring
  · by_cases h' : b < a
    · simp [h, h', ne_of_gt h']; ring
    · have : a = b := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst this
      simp

theorem det_Mk_sq (N : ℕ) : LinearMap.det (SumDifferenceEntryMap N) ^ 2 = 4 ^ (N * (N - 1) / 2) := by
  rw [sq, ← LinearMap.det_comp,
    ← LinearMap.det_conj (SumDifferenceEntryMap N ∘ₗ SumDifferenceEntryMap N) (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).symm, ← LinearMap.det_toMatrix']
  have hM : LinearMap.toMatrix' ((LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).symm.toLinearMap ∘ₗ (SumDifferenceEntryMap N ∘ₗ SumDifferenceEntryMap N) ∘ₗ
      (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).symm.symm.toLinearMap) =
      diagonal fun p : Fin N × Fin N => if p.1 = p.2 then (1 : ℝ) else 2 := by
    ext p q
    rw [LinearMap.toMatrix'_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm]
    change SumDifferenceEntryMap N (SumDifferenceEntryMap N _) p.1 p.2 = _
    rw [Mk_Mk]
    simp [LinearEquiv.curry, Pi.single_apply, diagonal_apply, Prod.ext_iff]
  rw [hM, det_diagonal]
  have hpt : ∀ p : Fin N × Fin N, (if p.1 = p.2 then (1 : ℝ) else 2) =
      (if p.1 < p.2 then 2 else 1) * (if p.2 < p.1 then 2 else 1) := by
    intro p
    by_cases h : p.1 < p.2
    · simp [h, ne_of_lt h, lt_asymm h]
    · by_cases h' : p.2 < p.1
      · simp [h, h', ne_of_gt h']
      · have : p.1 = p.2 := le_antisymm (not_lt.1 h') (not_lt.1 h)
        simp [this]
  rw [Finset.prod_congr rfl fun p _ => hpt p, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]
  rw [(card_lt N).1, (card_lt N).2, ← mul_pow]; norm_num

theorem hermitianCoordJacobian_holds : HermitianCoordJacobian := by
  intro N F
  have habs : |LinearMap.det (SumDifferenceEntryMap N)| = 2 ^ (N * (N - 1) / 2) := by
    have h : |LinearMap.det (SumDifferenceEntryMap N)| ^ 2 = (2 ^ (N * (N - 1) / 2)) ^ 2 := by
      rw [sq_abs, det_Mk_sq, ← pow_mul, mul_comm (N * (N - 1) / 2) 2, pow_mul]; norm_num
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h
  have hdet : LinearMap.det (SumDifferenceEntryMap N) ≠ 0 := by
    intro h; rw [h, abs_zero] at habs; exact (pow_ne_zero _ two_ne_zero) habs.symm
  let E := (LinearMap.equivOfDetNeZero (SumDifferenceEntryMap N) hdet).toContinuousLinearEquiv
  have hme : MeasurableEmbedding E := E.toHomeomorph.measurableEmbedding
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin N → Fin N → ℝ)) hdet
  have hE : (⇑E : (Fin N → Fin N → ℝ) → (Fin N → Fin N → ℝ)) = ⇑(SumDifferenceEntryMap N) := rfl
  set g : (Fin N → Fin N → ℝ) → ℂ := (PosDefHermitianCone N).indicator fun y => F (hm y) with hg
  have h1 : ∫ y, g (SumDifferenceEntryMap N y) = ∫ y, g y ∂(Measure.map (SumDifferenceEntryMap N) volume) := by
    rw [← hE, hme.integral_map]
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, habs] at h1
  have h2 : ∫ y, g (SumDifferenceEntryMap N y) = ∫ x, g (SumDifferenceEntryMap N (ps N x)) :=
    ((ps_mp N).integral_comp (ps N).measurableEmbedding (fun y => g (SumDifferenceEntryMap N y))).symm
  have hS : {x : (Fin N → ℝ) × (Up N → ℂ) | (ArtinGalois.AutZ.herm x.1 x.2).PosDef} = (fun x => SumDifferenceEntryMap N (ps N x)) ⁻¹' PosDefHermitianCone N := by
    ext x; simp [PosDefHermitianCone, hm_Mk_ps_eq_herm]
  have hSm : MeasurableSet {x : (Fin N → ℝ) × (Up N → ℂ) | (ArtinGalois.AutZ.herm x.1 x.2).PosDef} := by
    rw [hS]
    exact (measurableSet_posDefHermitianCone N).preimage ((SumDifferenceEntryMap N).continuous_of_finiteDimensional.measurable.comp (ps N).measurable)
  have h3 : (fun x => g (SumDifferenceEntryMap N (ps N x))) =
      Set.indicator {x : (Fin N → ℝ) × (Up N → ℂ) | (ArtinGalois.AutZ.herm x.1 x.2).PosDef} (fun x => F (ArtinGalois.AutZ.herm x.1 x.2)) := by
    funext x
    simp only [hg, Set.indicator, PosDefHermitianCone, Set.mem_ofPred_eq, hm_Mk_ps_eq_herm]
  rw [← integral_indicator (measurableSet_posDefHermitianCone N), ← integral_indicator hSm, ← h3, ← h2, h1, Complex.real_smul,
    ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

end ArtinGaloisProofs.GindikinIntegralSplit
