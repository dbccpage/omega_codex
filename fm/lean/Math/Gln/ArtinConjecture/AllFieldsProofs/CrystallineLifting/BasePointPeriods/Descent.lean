import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace ArtinAllFieldsProofs.BasePointCharacterPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section zp
theorem coeffRingCondition_padicInt : BreuilKisin.FF p ℤ_[p] := ⟨inferInstance, inferInstance⟩

theorem coef_padicInt : Coef p ℤ_[p] := (BreuilKisin.fn p ℤ_[p] coeffRingCondition_padicInt).1

theorem exists_eq_jD_padicInt (y : BdRPlusWithCoefficients p ℤ_[p]) : ∃ b : BdRPlus p, y = jD p ℤ_[p] b := by
  obtain ⟨c, hc⟩ := ((BreuilKisin.fn p ℤ_[p] coeffRingCondition_padicInt).2 1 ((Module.Basis.singleton (Fin 1) ℤ_[p]))).D.2 y
  refine ⟨c 0, ?_⟩
  rw [← hc]
  simp

theorem exists_deRham_algebraMap_padicInt_eq (A : Type) [CommRing A] [Algebra ℤ_[p] A] (r : ℤ_[p]) :
    ∃ b : BdRPlus p, coeffAinfToBdRPlus p A (aR p A (algebraMap ℤ_[p] A r)) = jD p A b := by
  obtain ⟨b, hb⟩ := exists_eq_jD_padicInt (coeffAinfToBdRPlus p ℤ_[p] (aR p ℤ_[p] r))
  have := congrArg (xD (Algebra.ofId ℤ_[p] A)) hb
  rw [PhiModuleTheory.Y.PeriodRingInclusion₂.xD_rD_aR, xD_jD_eq_jD] at this
  exact ⟨b, this⟩

theorem exists_iota_padicInt_period_eq {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) (c : BmaxPlusWithCoefficients p ℤ_[p]) :
    ∃ b : BdRPlus p, iota p A (PeriodModule.DualNumberPeriodSplitting.basePeriodInclusion A c) = jD p A b := by
  obtain ⟨b, hb⟩ := exists_eq_jD_padicInt (iota p ℤ_[p] c)
  refine ⟨b, ?_⟩
  rw [PeriodModule.DualNumberPeriodSplitting.basePeriodInclusion, PhiModuleTheory.Y.PeriodRingInclusion₂.iota_bmaxMap coef_padicInt hA, hb, xD_jD_eq_jD]
end zp

section lamD
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (hA' : BreuilKisin.FF p A') {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A')

def deRhamBasisSum (b : Fin d → BdRPlus p) : BdRPlusWithCoefficients p A' := ∑ m, coeffAinfToBdRPlus p A' (aR p A' (e m)) * jD p A' (b m)

include hA' in
theorem deRhamBasisSum_bijective : Function.Bijective (deRhamBasisSum e) := ((BreuilKisin.fn p A' hA').2 _ e).D

def periodBasisCoordinates (y : BdRPlusWithCoefficients p A') : Fin d → BdRPlus p := (Equiv.ofBijective _ (deRhamBasisSum_bijective hA' e)).symm y

theorem sumD_crdD_cancel (y : BdRPlusWithCoefficients p A') : deRhamBasisSum e (periodBasisCoordinates hA' e y) = y :=
  (Equiv.ofBijective _ (deRhamBasisSum_bijective hA' e)).apply_symm_apply y

theorem periodBasisCoordinates_deRhamBasisSum (b : Fin d → BdRPlus p) : periodBasisCoordinates hA' e (deRhamBasisSum e b) = b :=
  (Equiv.ofBijective _ (deRhamBasisSum_bijective hA' e)).symm_apply_apply b

theorem deRhamBasisSum_add (b b' : Fin d → BdRPlus p) : deRhamBasisSum e (b + b') = deRhamBasisSum e b + deRhamBasisSum e b' := by
  simp only [deRhamBasisSum, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

def deRhamLinearExtension (l : A' →ₗ[ℤ_[p]] A) : BdRPlusWithCoefficients p A' →+ BdRPlusWithCoefficients p A :=
  AddMonoidHom.mk' (fun y => ∑ m, coeffAinfToBdRPlus p A (aR p A (l (e m))) * jD p A (periodBasisCoordinates hA' e y m)) (fun u v => by
    have : periodBasisCoordinates hA' e (u + v) = periodBasisCoordinates hA' e u + periodBasisCoordinates hA' e v := by
      rw [← sumD_crdD_cancel hA' e u, ← sumD_crdD_cancel hA' e v, ← deRhamBasisSum_add, periodBasisCoordinates_deRhamBasisSum, periodBasisCoordinates_deRhamBasisSum, periodBasisCoordinates_deRhamBasisSum]
    simp only [this, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])

theorem deRhamLinearExtension_deRhamBasisSum (l : A' →ₗ[ℤ_[p]] A) (b : Fin d → BdRPlus p) :
    deRhamLinearExtension hA' e l (deRhamBasisSum e b) = ∑ m, coeffAinfToBdRPlus p A (aR p A (l (e m))) * jD p A (b m) := by
  simp only [deRhamLinearExtension, AddMonoidHom.mk'_apply, periodBasisCoordinates_deRhamBasisSum]

theorem deRhamLinearExtension_coefficient_mul (l : A' →ₗ[ℤ_[p]] A) (w : A') (x : BdRPlus p) :
    deRhamLinearExtension hA' e l (coeffAinfToBdRPlus p A' (aR p A' w) * jD p A' x) = coeffAinfToBdRPlus p A (aR p A (l w)) * jD p A x := by
  choose r hr using fun m => exists_eq_jD_padicInt (p := p) (coeffAinfToBdRPlus p ℤ_[p] (aR p ℤ_[p] (e.repr w m)))
  have hx : ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] (m : Fin d),
      coeffAinfToBdRPlus p B (aR p B (algebraMap ℤ_[p] B (e.repr w m))) = jD p B (r m) := fun B _ _ m => by
    have := congrArg (xD (Algebra.ofId ℤ_[p] B)) (hr m)
    rwa [PhiModuleTheory.Y.PeriodRingInclusion₂.xD_rD_aR, xD_jD_eq_jD] at this
  have e1 : coeffAinfToBdRPlus p A' (aR p A' w) * jD p A' x = deRhamBasisSum e (fun m => r m * x) := by
    conv_lhs => rw [← e.sum_repr w]
    simp only [deRhamBasisSum, map_sum, Finset.sum_mul, Algebra.smul_def, map_mul, hx A']
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e1, deRhamLinearExtension_deRhamBasisSum]
  conv_rhs => rw [← e.sum_repr w]
  simp only [map_sum, map_smul, Finset.sum_mul]
  simp only [Algebra.smul_def, map_mul, hx A]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem deRhamLinearExtension_baseChange_mul (hA : BreuilKisin.FF p A) {dA : ℕ} (eA : Module.Basis (Fin dA) ℤ_[p] A) (ι : A →ₐ[ℤ_[p]] A')
    (l : A' →ₗ[ℤ_[p]] A) (hl : ∀ a w, l (ι a * w) = a * l w) (X : BdRPlusWithCoefficients p A) (Y : BdRPlusWithCoefficients p A') :
    deRhamLinearExtension hA' e l (xD ι X * Y) = X * deRhamLinearExtension hA' e l Y := by
  conv_lhs => rw [← sumD_crdD_cancel hA eA X, ← sumD_crdD_cancel hA' e Y]
  conv_rhs => rw [← sumD_crdD_cancel hA eA X, ← sumD_crdD_cancel hA' e Y, deRhamLinearExtension_deRhamBasisSum]
  simp only [deRhamBasisSum, map_sum, map_mul, PhiModuleTheory.Y.PeriodRingInclusion₂.xD_rD_aR, xD_jD_eq_jD, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show ∀ a b c f : BdRPlusWithCoefficients p A', a * b * (c * f) = a * c * (b * f) from fun a b c f => by ring, ← map_mul,
    ← map_mul, ← map_mul, deRhamLinearExtension_coefficient_mul, hl, map_mul, map_mul, map_mul]
  ring

theorem iota_linearExtension_eq_deRhamLinearExtension (hA : Coef p A) (hcA' : Coef p A') 
    (l : A' →ₗ[ℤ_[p]] A) (u : BmaxPlusWithCoefficients p A') :
    iota p A (PeriodModule.PeriodRingLinearExtension.coordinatewiseExtension hA' e l u) = deRhamLinearExtension hA' e l (iota p A' u) := by
  choose b hb using fun c => exists_eq_jD_padicInt (p := p) (iota p ℤ_[p] c)
  have hj : ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] (hB : Coef p B) (c : BmaxPlusWithCoefficients p ℤ_[p]),
      iota p B (PeriodModule.DualNumberPeriodSplitting.basePeriodInclusion B c) = jD p B (b c) := fun B _ _ hB c => by
    rw [PeriodModule.DualNumberPeriodSplitting.basePeriodInclusion, PhiModuleTheory.Y.PeriodRingInclusion₂.iota_bmaxMap coef_padicInt hB, hb, xD_jD_eq_jD]
  conv_rhs => rw [← PeriodModule.PeriodRingLinearExtension.basisCombination_coord hA' e u]
  conv_lhs => rw [← PeriodModule.PeriodRingLinearExtension.basisCombination_coord hA' e u, PeriodModule.PeriodRingLinearExtension.coordinatewiseExtension_basisCombination]
  rw [← coe_bmaxToDeRham_eq_iota hA, ← coe_bmaxToDeRham_eq_iota hcA']
  simp only [PeriodModule.PeriodRingLinearExtension.basisCombination, map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coe_bmaxToDeRham_eq_iota hA, coe_bmaxToDeRham_eq_iota hcA', PhiModuleTheory.Y.PeriodRingInclusion₂.iota_bmax_coefficient hA, PhiModuleTheory.Y.PeriodRingInclusion₂.iota_bmax_coefficient hcA', hj A hA, hj A' hcA', deRhamLinearExtension_coefficient_mul]

end lamD

section per
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')

theorem has_desc {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {k : Sg E → ℕ}
    (h : PeriodModule.HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g (fun σ => k (PeriodModule.BaseCoefficientField.rs hE σ))) :
    PeriodModule.HasPer H V (AlgHom.id ℤ_[p] (OE E)) g k := by
  obtain ⟨z, hz, hz0⟩ := h
  obtain ⟨l, hl, h0⟩ := PeriodModule.PeriodVanishingAscent.ex_nz hE z hz0
  obtain ⟨h1, h2, h3⟩ := PeriodModule.BaseCoefficientField.per_coarse hE k _ (fun σ => rfl) hz
  refine ⟨_, ⟨PeriodModule.PeriodVanishingAscent.phi_tr l h1, PeriodModule.PeriodVanishingAscent.gal_tr hE l hl hV h2, fun σ i => ?_⟩, h0⟩
  obtain ⟨D, hD⟩ := h3 σ i
  rw [xD_id_apply, iota_linearExtension_eq_deRhamLinearExtension PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers (PeriodModule.DualNumberPeriodSplitting.bO E') (integers_isCoefficientRing E) (integers_isCoefficientRing E') l,
    ← deRhamLinearExtension_baseChange_mul PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers (PeriodModule.DualNumberPeriodSplitting.bO E') PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers (PeriodModule.DualNumberPeriodSplitting.bO E) (inc hE) l hl, hD,
    ← xD_xiD (inc hE), ← map_pow, deRhamLinearExtension_baseChange_mul PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers (PeriodModule.DualNumberPeriodSplitting.bO E') PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers (PeriodModule.DualNumberPeriodSplitting.bO E) (inc hE) l hl]
  exact dvd_mul_right _ _

end per
end
end ArtinAllFieldsProofs.BasePointCharacterPeriods
