import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

instance mvPowerSeries_fin_isDomain : IsDomain (MvPowerSeries (Fin g) C') := NoZeroDivisors.to_isDomain _

def tateGaussField (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (ρ : Fin g → ℝ) : Type _ :=
  FractionRing (polyradiusTateAlgebra C' g ρ)

variable (ρ : Fin g → ℝ)

instance tateGaussField_field : Field (tateGaussField C' g ρ) :=
  inferInstanceAs (Field (FractionRing (polyradiusTateAlgebra C' g ρ)))

instance tateGaussField_algebra : Algebra (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) :=
  inferInstanceAs (Algebra (polyradiusTateAlgebra C' g ρ) (FractionRing (polyradiusTateAlgebra C' g ρ)))

instance tateGaussField_frac : IsFractionRing (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) :=
  inferInstanceAs (IsFractionRing (polyradiusTateAlgebra C' g ρ) (FractionRing (polyradiusTateAlgebra C' g ρ)))

def tateConst (a : C') : polyradiusTateAlgebra C' g ρ :=
  ⟨MvPowerSeries.C a, MvPowerSeries.isRestricted_C ρ a⟩

variable [hρ : Fact (∀ i, 0 < ρ i)]

def gaussFieldAbs : AbsoluteValue (tateGaussField C' g ρ) ℝ := fracGaussAbsoluteValue C' hρ.out

instance tateGaussField_normedField : NormedField (tateGaussField C' g ρ) := (gaussFieldAbs (C' := C') ρ).toNormedField

theorem tateGaussField_norm_eq_gaussFieldAbs (x : tateGaussField C' g ρ) : ‖x‖ = gaussFieldAbs (C' := C') ρ x := rfl

theorem norm_algebraMap_tateGaussField_eq_gaussNorm (f : polyradiusTateAlgebra C' g ρ) :
    ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) f‖ =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C') := by
  change (fracGaussValuation C' hρ.out (algebraMap _ (FractionRing (polyradiusTateAlgebra C' g ρ)) f) : ℝ) = _
  rw [fracGaussValuation, Valuation.extendToLocalization_apply_map_apply]
  rfl

theorem tateGaussField_norm_add_le_max (x y : tateGaussField C' g ρ) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := (fracGaussValuation C' hρ.out).map_add x y
  change (fracGaussValuation C' hρ.out (x + y) : ℝ) ≤ max (fracGaussValuation C' hρ.out x : ℝ) (fracGaussValuation C' hρ.out y : ℝ)
  exact_mod_cast h

instance tateGaussField_ultra : IsUltrametricDist (tateGaussField C' g ρ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (tateGaussField_norm_add_le_max ρ)

theorem norm_algebraMap_tateConst (a : C') :
    ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ a)‖ = ‖a‖ := by
  rw [norm_algebraMap_tateGaussField_eq_gaussNorm]
  exact polyradiusGaussNorm_C ρ a

instance tateGaussFieldNontriviallyNormedField : NontriviallyNormedField (tateGaussField C' g ρ) where
  __ := tateGaussField_normedField ρ
  non_trivial := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := C')
    exact ⟨_, (norm_algebraMap_tateConst ρ a).symm ▸ ha⟩

section deriv

variable {ρ}

def derivationDualNumberHom (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) :
    polyradiusTateAlgebra C' g ρ →+* DualNumber (tateGaussField C' g ρ) where
  toFun a := TrivSqZeroExt.inl (algebraMap _ (tateGaussField C' g ρ) a) +
    TrivSqZeroExt.inr (algebraMap _ (tateGaussField C' g ρ) (D a))
  map_one' := by
    have h1 : D 1 = 0 := by
      have := hD 1 1
      simp only [mul_one, one_mul] at this
      linear_combination -this
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_one,
        add_zero, TrivSqZeroExt.fst_one]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, h1, map_zero,
        zero_add, TrivSqZeroExt.snd_one]
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_mul,
        add_zero, TrivSqZeroExt.fst_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, hD, map_add,
        map_mul, zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_zero,
        add_zero, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_zero]
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
        add_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, map_add,
        zero_add]

theorem derivationDualNumberHom_unit (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (y : nonZeroDivisors (polyradiusTateAlgebra C' g ρ)) :
    IsUnit (derivationDualNumberHom D hD y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [derivationDualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, isUnit_iff_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

def derivationDualNumberLift (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) : tateGaussField C' g ρ →+* DualNumber (tateGaussField C' g ρ) :=
  IsLocalization.lift (M := nonZeroDivisors (polyradiusTateAlgebra C' g ρ)) (derivationDualNumberHom_unit D hD)

theorem derivationDualNumberLift_fst (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (x : tateGaussField C' g ρ) :
    (derivationDualNumberLift D hD x).fst = x := by
  have : (TrivSqZeroExt.fstHom (tateGaussField C' g ρ) (tateGaussField C' g ρ) (tateGaussField C' g ρ)).toRingHom.comp
      (derivationDualNumberLift D hD) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (polyradiusTateAlgebra C' g ρ))
    ext a
    simp only [derivationDualNumberLift, RingHom.coe_comp, Function.comp_apply, IsLocalization.lift_eq,
      derivationDualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, RingHom.id_apply]
  exact congrArg (fun φ : tateGaussField C' g ρ →+* tateGaussField C' g ρ => φ x) this

def gaussFieldDerivation (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) : tateGaussField C' g ρ →+ tateGaussField C' g ρ where
  toFun x := (derivationDualNumberLift D hD x).snd
  map_zero' := by simp
  map_add' x y := by simp

theorem gaussFieldDerivation_alg (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (a : polyradiusTateAlgebra C' g ρ) :
    gaussFieldDerivation D hD (algebraMap _ _ a) = algebraMap _ _ (D a) := by
  simp only [gaussFieldDerivation, derivationDualNumberLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, IsLocalization.lift_eq,
    derivationDualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem gaussFieldDerivation_mul (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (x y : tateGaussField C' g ρ) :
    gaussFieldDerivation D hD (x * y) = gaussFieldDerivation D hD x * y + x * gaussFieldDerivation D hD y := by
  simp only [gaussFieldDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul,
    derivationDualNumberLift_fst, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem gaussFieldDerivation_le (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (ε : ℝ) (hε : 0 ≤ ε)
    (hDle : ∀ a : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm ρ (D a : MvPowerSeries (Fin g) C') ≤
      ε * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C')) (x : tateGaussField C' g ρ) :
    ‖gaussFieldDerivation D hD x‖ ≤ ε * ‖x‖ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  set A := algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a
  set Bb := algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b
  have hB : Bb ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hBn : 0 < ‖Bb‖ := norm_pos_iff.mpr hB
  have key : gaussFieldDerivation D hD (A / Bb) * Bb =
      algebraMap _ _ (D a) - A / Bb * algebraMap _ _ (D b) := by
    have h := gaussFieldDerivation_mul D hD (A / Bb) Bb
    rw [div_mul_cancel₀ A hB, gaussFieldDerivation_alg, gaussFieldDerivation_alg] at h
    rw [h]; ring
  have hDa : ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (D a)‖ ≤ ε * ‖A‖ := by
    rw [norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]; exact hDle a
  have hDb : ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (D b)‖ ≤ ε * ‖Bb‖ := by
    rw [norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]; exact hDle b
  have hR : ε * ‖A / Bb‖ * ‖Bb‖ = ε * ‖A‖ := by
    rw [norm_div, mul_assoc, div_mul_cancel₀ _ hBn.ne']
  have h1 : ‖gaussFieldDerivation D hD (A / Bb)‖ * ‖Bb‖ ≤ ε * ‖A / Bb‖ * ‖Bb‖ := by
    rw [← norm_mul, key, hR, sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hDa ?_)
    rw [norm_neg, norm_mul]
    calc ‖A / Bb‖ * ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (D b)‖
        ≤ ‖A / Bb‖ * (ε * ‖Bb‖) := mul_le_mul_of_nonneg_left hDb (norm_nonneg _)
      _ = ε * ‖A / Bb‖ * ‖Bb‖ := by ring
      _ = ε * ‖A‖ := hR
  exact le_of_mul_le_mul_right h1 hBn

end deriv

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
