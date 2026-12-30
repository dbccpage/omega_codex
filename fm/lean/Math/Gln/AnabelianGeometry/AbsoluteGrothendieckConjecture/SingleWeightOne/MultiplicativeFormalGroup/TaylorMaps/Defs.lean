import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.Units

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def addTaylorSeries {R : Type*} [CommRing R] {m : ℕ} (f : MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) (MvPowerSeries (Fin m) R) := fun J => mvHasseDerivCommRing J f

theorem coeff_Taf {R : Type*} [CommRing R] {m : ℕ} (J : Fin m →₀ ℕ)
    (f : MvPowerSeries (Fin m) R) : coeff J (addTaylorSeries f) = mvHasseDerivCommRing J f := rfl

def addTaylorRingHom {R : Type*} [CommRing R] {m : ℕ} :
    MvPowerSeries (Fin m) R →+* MvPowerSeries (Fin m) (MvPowerSeries (Fin m) R) where
  toFun := addTaylorSeries
  map_one' := by
    classical
    ext I : 1
    rw [coeff_Taf, mvHasseDerivCommRing_one, coeff_one]
  map_mul' f g := by
    ext I : 1
    rw [coeff_Taf, coeff_mul, mvHasseDerivCommRing_mul]
    rfl
  map_zero' := by
    ext I : 1
    rw [coeff_Taf, mvHasseDerivCommRing_of_zero, map_zero]
  map_add' f g := by
    ext I : 1
    rw [coeff_Taf, map_add, coeff_Taf, coeff_Taf]
    exact mvHasseDerivCommRing_add I f g

theorem coeff_addTaylorRingHom {R : Type*} [CommRing R] {m : ℕ} (J : Fin m →₀ ℕ)
    (f : MvPowerSeries (Fin m) R) : coeff J (addTaylorRingHom f) = mvHasseDerivCommRing J f := rfl

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def powMulLogFamily (n : ℕ) : Fin S.g → S.PS := fun j => C ((p : Cp) ^ n) * multLeafLogCoord S hgh j

theorem constantCoeff_logOnePlusVar_eq_zero (i : Fin S.g) : constantCoeff (logOnePlusVar S i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i)
    (fun _ => constantCoeff_X i) mulFormalLog_const

theorem powMulLogFamily_const (n : ℕ) (j : Fin S.g) : constantCoeff (powMulLogFamily S hgh n j) = 0 := by
  simp [powMulLogFamily, multLeafLogCoord, map_sum, constantCoeff_logOnePlusVar_eq_zero]

theorem hasSubst_powMulLogFamily (n : ℕ) : HasSubst (powMulLogFamily S hgh n) :=
  hasSubst_of_constantCoeff_zero (powMulLogFamily_const S hgh n)

def levelRestrictionHom (n : ℕ) : S.Ainf →+* S.PS :=
  (substAlgHom (hasSubst_powMulLogFamily S hgh n)).toRingHom.comp (ainfExpMap S)

theorem ainfExpMapScaled_eq_levelRestrictionHom (n : ℕ) (x : S.Ainf) : ainfExpMapScaled S hgh n x = levelRestrictionHom S hgh n x := by
  rw [levelRestrictionHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem levelTaylor_Psi_mono (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfExpMap S (S.mono a f) = f * S.expLin (S.lin a) := by
  show groupAlgebraExpMap S (AddMonoidAlgebra.single a f) = _
  exact groupAlgebraExpMap_single S a f

theorem ainfExpMapScaled_mono_zero (n : ℕ) (f : S.PS) :
    ainfExpMapScaled S hgh n (S.mono 0 f) = MvPowerSeries.subst (powMulLogFamily S hgh n) f := by
  rw [ainfExpMapScaled, levelTaylor_Psi_mono, aedeca_lin_zero, aedeca_expLin_zero, mul_one]
  rfl

def monoZeroRingHom : S.PS →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp AddMonoidAlgebra.singleZeroRingHom

theorem monoZeroRingHom_apply (f : S.PS) : monoZeroRingHom S f = S.mono 0 f := rfl

theorem monoZeroRingHom_C (c : Cp) : monoZeroRingHom S (C c) = algebraMap Cp S.Ainf c := rfl

def constLogShiftFamily (n : ℕ) : Fin S.g → MvPowerSeries (Fin S.g) S.PS :=
  fun j => mapConstCoeffSeries S (powMulLogFamily S hgh n j)

theorem hasSubst_V (n : ℕ) : HasSubst (constLogShiftFamily S hgh n) :=
  hasSubst_of_constantCoeff_zero fun j => by
    rw [constLogShiftFamily, mapConstCoeffSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, powMulLogFamily_const, map_zero]

def shiftedTaylorHom (n : ℕ) : S.PS →+* MvPowerSeries (Fin S.g) S.PS where
  toFun f := MvPowerSeries.subst (constLogShiftFamily S hgh n) (addTaylorRingHom f)
  map_one' := by
    rw [map_one, ← map_one (MvPowerSeries.C (σ := Fin S.g) (R := S.PS)), subst_C, map_one]
  map_mul' f g := by rw [map_mul, subst_mul (hasSubst_V S hgh n)]
  map_zero' := by
    rw [map_zero, ← map_zero (MvPowerSeries.C (σ := Fin S.g) (R := S.PS)), subst_C, map_zero]
  map_add' f g := by rw [map_add, subst_add (hasSubst_V S hgh n)]

theorem shiftedTaylorHom_apply (n : ℕ) (f : S.PS) :
    shiftedTaylorHom S hgh n f = MvPowerSeries.subst (constLogShiftFamily S hgh n) (addTaylorRingHom f) := rfl

def monoZeroShiftedTaylor (n : ℕ) : S.PS →+* MvPowerSeries (Fin S.g) S.Ainf :=
  (MvPowerSeries.map (monoZeroRingHom S)).comp (shiftedTaylorHom S hgh n)

def restrictedMonomial (n : ℕ) (a : padicRationalSpace p S.h) : S.PS := ainfExpMapScaled S hgh n (S.mono a 1)

theorem restrictedMonomial_add (n : ℕ) (a b : padicRationalSpace p S.h) :
    restrictedMonomial S hgh n (a + b) = restrictedMonomial S hgh n a * restrictedMonomial S hgh n b := by
  have h : S.mono (a + b) 1 = S.mono a 1 * S.mono b 1 := by rw [mono_mul_mono_eq, mul_one]
  rw [restrictedMonomial, restrictedMonomial, restrictedMonomial, h]
  simp only [ainfExpMapScaled_eq_levelRestrictionHom, map_mul]

theorem restrictedMonomial_zero (n : ℕ) : restrictedMonomial S hgh n 0 = 1 := by
  rw [restrictedMonomial, mono_zero_one, ainfExpMapScaled_eq_levelRestrictionHom, map_one]

def monomialTaylorMonoidHom (n : ℕ) : Multiplicative (padicRationalSpace p S.h) →* MvPowerSeries (Fin S.g) S.Ainf where
  toFun a := C (S.mono (Multiplicative.toAdd a) 1) *
    MvPowerSeries.map (algebraMap Cp S.Ainf) (restrictedMonomial S hgh n (Multiplicative.toAdd a))
  map_one' := by
    show C (S.mono 0 1) * MvPowerSeries.map (algebraMap Cp S.Ainf) (restrictedMonomial S hgh n 0) = 1
    rw [restrictedMonomial_zero, mono_zero_one, map_one, map_one, one_mul]
  map_mul' a b := by
    show C (S.mono (Multiplicative.toAdd a + Multiplicative.toAdd b) 1) *
        MvPowerSeries.map (algebraMap Cp S.Ainf)
          (restrictedMonomial S hgh n (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
    have h : S.mono (Multiplicative.toAdd a + Multiplicative.toAdd b) 1 =
        S.mono (Multiplicative.toAdd a) 1 * S.mono (Multiplicative.toAdd b) 1 := by
      rw [mono_mul_mono_eq, mul_one]
    rw [restrictedMonomial_add, h, map_mul, map_mul]
    ring

def levelTaylorOnGroupAlgebra (n : ℕ) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* MvPowerSeries (Fin S.g) S.Ainf :=
  AddMonoidAlgebra.liftNCRingHom (monoZeroShiftedTaylor S hgh n) (monomialTaylorMonoidHom S hgh n)
    (fun _ _ => Commute.all _ _)

theorem levelTaylorOnGroupAlgebra_single (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    levelTaylorOnGroupAlgebra S hgh n (AddMonoidAlgebra.single a f) =
      monoZeroShiftedTaylor S hgh n f * (C (S.mono a 1) * MvPowerSeries.map (algebraMap Cp S.Ainf)
        (restrictedMonomial S hgh n a)) := by
  rw [levelTaylorOnGroupAlgebra, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
