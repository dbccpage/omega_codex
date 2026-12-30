import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.SeveralComplexVariables.HolomorphicIsSmooth
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {n : ℕ}

def reverseFirstVar (M : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ d ∈ p.support, monomial (Finsupp.update d 0 (M - d 0)) (coeff d p)

theorem aeval_reverseFirstVar {S : Type} [CommRing S] [Algebra ℂ S] (M : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ)
    (hM : ∀ d ∈ p.support, d 0 ≤ M) (x : Fin (n + 1) → S) (u : Sˣ) (hx : x 0 = u) :
    aeval x (reverseFirstVar M p) = (u : S) ^ M * aeval (Function.update x 0 (↑u⁻¹ : S)) p := by
  conv_rhs => rw [p.as_sum]
  simp only [reverseFirstVar, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => by simp), Finsupp.prod_fintype _ _ (fun i => by simp),
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hs : ∀ i : Fin n, Function.update x 0 (↑u⁻¹ : S) i.succ = x i.succ := fun i =>
    Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have hd' : ∀ i : Fin n, (Finsupp.update d 0 (M - d 0)) i.succ = d i.succ := fun i => by
    rw [Finsupp.update_apply, if_neg (Fin.succ_ne_zero i)]
  simp only [hs, hd', Finsupp.update_apply, Function.update_self, hx, if_true]
  have hle := hM d hd
  have hu : (u : S) ^ M = (u : S) ^ (M - d 0) * (u : S) ^ d 0 := by rw [← pow_add, Nat.sub_add_cancel hle]
  have hinv : (u : S) ^ d 0 * (↑u⁻¹ : S) ^ d 0 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hu]
  linear_combination (-(algebraMap ℂ S (coeff d p) * (u : S) ^ (M - d 0) * ∏ i : Fin n, x i.succ ^ d i.succ)) * hinv

theorem map_inv_unit {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (u : Sˣ) (w : S'ˣ)
    (h : f u = w) : f ↑u⁻¹ = ↑w⁻¹ := by
  calc f ↑u⁻¹ = f ↑u⁻¹ * ((w : S') * ↑w⁻¹) := by simp
    _ = f (↑u⁻¹ * ↑u) * ↑w⁻¹ := by rw [map_mul, h, mul_assoc]
    _ = ↑w⁻¹ := by simp

theorem aeval_alg {S : Type} [CommRing S] [Algebra (MvPolynomial (Fin (n + 1)) ℂ) S] [Algebra ℂ S]
    [IsScalarTower ℂ (MvPolynomial (Fin (n + 1)) ℂ) S] (p : MvPolynomial (Fin (n + 1)) ℂ) :
    aeval (fun i => algebraMap (MvPolynomial (Fin (n + 1)) ℂ) S (X i)) p = algebraMap _ S p := by
  have : aeval (fun i => algebraMap (MvPolynomial (Fin (n + 1)) ℂ) S (X i)) =
      IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin (n + 1)) ℂ) S := MvPolynomial.algHom_ext fun i => by simp
  rw [this]; rfl

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {n : ℕ}

def polyAtInfinity (μ : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin (n + 1)) ℂ := X 0 * reverseFirstVar (degreeOf 0 μ) μ

theorem degB (μ : MvPolynomial (Fin (n + 1)) ℂ) : ∀ d ∈ μ.support, d 0 ≤ degreeOf 0 μ :=
  fun _ hd => monomial_le_degreeOf 0 hd

theorem aeval_inf {S : Type} [CommRing S] [Algebra ℂ S] (μ : MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin (n + 1) → S) (u : Sˣ) (hx : x 0 = u) :
    aeval x (polyAtInfinity μ) = (u : S) ^ (degreeOf 0 μ + 1) * aeval (Function.update x 0 (↑u⁻¹ : S)) μ := by
  rw [polyAtInfinity, map_mul, aeval_X, aeval_reverseFirstVar _ μ (degB μ) x u hx, hx]
  ring

def variableImages (S : Type) [CommRing S] [Algebra (MvPolynomial (Fin (n + 1)) ℂ) S] : Fin (n + 1) → S :=
  fun i => algebraMap (MvPolynomial (Fin (n + 1)) ℂ) S (X i)

theorem alg_C {S : Type} [CommRing S] [Algebra (MvPolynomial (Fin (n + 1)) ℂ) S] [Algebra ℂ S]
    [IsScalarTower ℂ (MvPolynomial (Fin (n + 1)) ℂ) S] (a : ℂ) :
    algebraMap (MvPolynomial (Fin (n + 1)) ℂ) S (C a) = algebraMap ℂ S a := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (n + 1)) ℂ) S, MvPolynomial.algebraMap_eq]

variable {μ : MvPolynomial (Fin (n + 1)) ℂ}

def vU (hμ : X 0 ∣ μ) : (Localization.Away μ)ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap _ (Localization.Away μ)) hμ)
    (IsLocalization.Away.algebraMap_isUnit μ)).unit

theorem coe_vU_eq_algebraMap_X_zero (hμ : X 0 ∣ μ) : ((vU hμ : (Localization.Away μ)ˣ) : Localization.Away μ) =
    algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (Localization.Away μ) (X 0) := IsUnit.unit_spec _

variable (μ) in
def wU : (Localization.Away (polyAtInfinity μ))ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap _ (Localization.Away (polyAtInfinity μ))) (dvd_mul_right (X 0) _))
    (IsLocalization.Away.algebraMap_isUnit (polyAtInfinity μ))).unit

variable (μ) in
theorem coe_wU_eq_algebraMap_X : ((wU μ : (Localization.Away (polyAtInfinity μ))ˣ) : Localization.Away (polyAtInfinity μ)) =
    algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (Localization.Away (polyAtInfinity μ)) (X 0) := IsUnit.unit_spec _

def invertFirstVar (hμ : X 0 ∣ μ) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Localization.Away μ :=
  aeval (Function.update (variableImages _) 0 ↑(vU hμ)⁻¹)

variable (μ) in
def invertFirstVarAtInfinity : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Localization.Away (polyAtInfinity μ) :=
  aeval (Function.update (variableImages _) 0 ↑(wU μ)⁻¹)

theorem invertFirstVar_polyAtInfinity (hμ : X 0 ∣ μ) : invertFirstVar hμ (polyAtInfinity μ) =
    ↑(vU hμ)⁻¹ ^ (degreeOf 0 μ + 1) * algebraMap _ (Localization.Away μ) μ := by
  rw [invertFirstVar, aeval_inf μ _ (vU hμ)⁻¹ (by simp), Function.update_idem, inv_inv]
  have h0 : variableImages (Localization.Away μ) 0 = ↑(vU hμ) := (coe_vU_eq_algebraMap_X_zero hμ).symm
  rw [← h0, Function.update_eq_self]
  exact congrArg _ (aeval_alg μ)

theorem isUnit_invertFirstVar_polyAtInfinity (hμ : X 0 ∣ μ) : IsUnit (invertFirstVar hμ (polyAtInfinity μ)) := by
  rw [invertFirstVar_polyAtInfinity]
  exact ((Units.isUnit _).pow _).mul (IsLocalization.Away.algebraMap_isUnit μ)

variable (μ) in
theorem alg_inf : algebraMap _ (Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) =
    ↑(wU μ) ^ (degreeOf 0 μ + 1) * invertFirstVarAtInfinity μ μ := by
  rw [← aeval_alg (polyAtInfinity μ)]
  have h0 : variableImages (Localization.Away (polyAtInfinity μ)) 0 = ↑(wU μ) := (coe_wU_eq_algebraMap_X μ).symm
  exact aeval_inf μ (variableImages _) (wU μ) h0

variable (μ) in
theorem isUnit_invertFirstVarAtInfinity_self : IsUnit (invertFirstVarAtInfinity μ μ) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ)
  rw [alg_inf] at h
  exact isUnit_of_mul_isUnit_right h

def awayInfinityToAway (hμ : X 0 ∣ μ) : Localization.Away (polyAtInfinity μ) →+* Localization.Away μ :=
  IsLocalization.Away.lift (polyAtInfinity μ) (g := (invertFirstVar hμ).toRingHom) (isUnit_invertFirstVar_polyAtInfinity hμ)

variable (μ) in
def awayToAwayInfinity : Localization.Away μ →+* Localization.Away (polyAtInfinity μ) :=
  IsLocalization.Away.lift μ (g := (invertFirstVarAtInfinity μ).toRingHom) (isUnit_invertFirstVarAtInfinity_self μ)

theorem awayInfinityToAway_algebraMap (hμ : X 0 ∣ μ) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    awayInfinityToAway hμ (algebraMap _ _ p) = invertFirstVar hμ p := IsLocalization.Away.lift_eq _ _ p

variable (μ) in
theorem awayToAwayInfinity_algebraMap (p : MvPolynomial (Fin (n + 1)) ℂ) :
    awayToAwayInfinity μ (algebraMap _ _ p) = invertFirstVarAtInfinity μ p := IsLocalization.Away.lift_eq _ _ p

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {n : ℕ} {μ : MvPolynomial (Fin (n + 1)) ℂ}

theorem awayInfinityToAway_comp_awayToAwayInfinity (hμ : X 0 ∣ μ) : (awayInfinityToAway hμ).comp (awayToAwayInfinity μ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers μ) (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away (polyAtInfinity μ)) a, awayInfinityToAway_algebraMap, invertFirstVar, aeval_C,
      alg_C (n := n) (S := Localization.Away μ)]
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : awayInfinityToAway hμ ↑(wU μ) = ↑(vU hμ)⁻¹ := by rw [coe_wU_eq_algebraMap_X, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X, Function.update_self]
      rw [Function.update_self, map_inv_unit (awayInfinityToAway hμ) (wU μ) (vU hμ)⁻¹ h, inv_inv, coe_vU_eq_algebraMap_X_zero]
    · rw [Function.update_of_ne hi, variableImages, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X, Function.update_of_ne hi, variableImages]

theorem awayToAwayInfinity_comp_awayInfinityToAway (hμ : X 0 ∣ μ) : (awayToAwayInfinity μ).comp (awayInfinityToAway hμ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (polyAtInfinity μ))
    (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayInfinityToAway_algebraMap, invertFirstVar, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away μ) a, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_C,
      alg_C (n := n) (S := Localization.Away (polyAtInfinity μ))]
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : awayToAwayInfinity μ ↑(vU hμ) = ↑(wU μ)⁻¹ := by rw [coe_vU_eq_algebraMap_X_zero, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X, Function.update_self]
      rw [Function.update_self, map_inv_unit (awayToAwayInfinity μ) (vU hμ) (wU μ)⁻¹ h, inv_inv, coe_wU_eq_algebraMap_X]
    · rw [Function.update_of_ne hi, variableImages, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X, Function.update_of_ne hi, variableImages]

theorem awayInfinityToAway_bijective (hμ : X 0 ∣ μ) : Function.Bijective (awayInfinityToAway hμ) :=
  ⟨Function.LeftInverse.injective (g := awayToAwayInfinity μ) fun x => RingHom.congr_fun (awayToAwayInfinity_comp_awayInfinityToAway hμ) x,
    Function.RightInverse.surjective (g := awayToAwayInfinity μ) fun x => RingHom.congr_fun (awayInfinityToAway_comp_awayToAwayInfinity hμ) x⟩

theorem awayMap_alg {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (r x : A) :
    Localization.awayMap f r (algebraMap A _ x) = algebraMap S _ (f x) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

section inf
variable {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] B)

def tU (hμ : X 0 ∣ μ) : (Localization.Away (P.toRingHom μ))ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap B (Localization.Away (P.toRingHom μ))) (map_dvd P.toRingHom hμ))
    (IsLocalization.Away.algebraMap_isUnit (P.toRingHom μ))).unit

theorem coe_tU_eq_algebraMap (hμ : X 0 ∣ μ) : ((tU P hμ : (Localization.Away (P.toRingHom μ))ˣ) : Localization.Away (P.toRingHom μ)) =
    algebraMap B (Localization.Away (P.toRingHom μ)) (P.toRingHom (X 0)) := IsUnit.unit_spec _

def CoordinatesAtInfinity (hμ : X 0 ∣ μ) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Localization.Away (P.toRingHom μ) :=
  aeval (Function.update (fun i => algebraMap B (Localization.Away (P.toRingHom μ)) (P.toRingHom (X i))) 0 ↑(tU P hμ)⁻¹)

theorem coordinatesAtInfinity_eq_comp (hμ : X 0 ∣ μ) :
    (CoordinatesAtInfinity P hμ).toRingHom = (Localization.awayMap P.toRingHom μ).comp (invertFirstVar hμ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · change CoordinatesAtInfinity P hμ (C a) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (C a))
    rw [CoordinatesAtInfinity, invertFirstVar, aeval_C, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away μ), awayMap_alg,
      IsScalarTower.algebraMap_apply ℂ B (Localization.Away (P.toRingHom μ))]
    exact congrArg _ (P.commutes a).symm
  · change CoordinatesAtInfinity P hμ (X i) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (X i))
    rw [CoordinatesAtInfinity, invertFirstVar, aeval_X, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : Localization.awayMap P.toRingHom μ ↑(vU hμ) = ↑(tU P hμ) := by
        rw [coe_vU_eq_algebraMap_X_zero, awayMap_alg, coe_tU_eq_algebraMap]
      rw [Function.update_self, Function.update_self]
      exact (map_inv_unit _ (vU hμ) (tU P hμ) h).symm
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, variableImages, awayMap_alg]

theorem exists_isUnit_coordinatesAtInfinity_polyAtInfinity (hμ : X 0 ∣ μ) (hfin : (Localization.awayMap P.toRingHom μ).Finite)
    (het : (Localization.awayMap P.toRingHom μ).Etale) : ∃ hQ : IsUnit (CoordinatesAtInfinity P hμ (polyAtInfinity μ)),
    (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (CoordinatesAtInfinity P hμ).toRingHom) hQ).Finite ∧
    (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (CoordinatesAtInfinity P hμ).toRingHom) hQ).Etale := by
  have hQ : IsUnit (CoordinatesAtInfinity P hμ (polyAtInfinity μ)) := by
    have : CoordinatesAtInfinity P hμ (polyAtInfinity μ) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (polyAtInfinity μ)) :=
      RingHom.congr_fun (coordinatesAtInfinity_eq_comp P hμ) (polyAtInfinity μ)
    rw [this]
    exact (isUnit_invertFirstVar_polyAtInfinity hμ).map _
  refine ⟨hQ, ?_⟩
  have e : IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (CoordinatesAtInfinity P hμ).toRingHom) hQ =
      (Localization.awayMap P.toRingHom μ).comp (awayInfinityToAway hμ) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (polyAtInfinity μ)) ?_
    rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, awayInfinityToAway, IsLocalization.Away.lift_comp, coordinatesAtInfinity_eq_comp]
  rw [e]
  exact ⟨hfin.comp (RingHom.Finite.of_surjective _ (awayInfinityToAway_bijective hμ).2),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (awayInfinityToAway_bijective hμ)) het⟩

end inf

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace PolynomialGrowthBound

theorem eval_polyAtInfinity {n : ℕ} (μ : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) (s : ℂ) (hs : s ≠ 0)
    (hx : x 0 = s) :
    eval x (LocalisationAtInfinity.polyAtInfinity μ) = s ^ (degreeOf 0 μ + 1) * eval (Function.update x 0 s⁻¹) μ := by
  have h := LocalisationAtInfinity.aeval_inf μ x (Units.mk0 s hs) (by simp [hx])
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val] at h
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact h

theorem eval_polyAtInfinity_add_single {n : ℕ} (μ : MvPolynomial (Fin (n + 1)) ℂ) (c : Fin (n + 1) → ℂ) (hc : c 0 = 0) (s : ℂ)
    (hs : s ≠ 0) :
    eval (c + Pi.single 0 s) (LocalisationAtInfinity.polyAtInfinity μ) =
      s ^ (degreeOf 0 μ + 1) * eval (Function.update (c + Pi.single 0 s) 0 s⁻¹) μ :=
  eval_polyAtInfinity μ _ s hs (by simp [hc])

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open MvPolynomial
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GenericEtaleMonic

theorem frac_etale (R A L : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A] [Algebra R A]
    [Module.Finite R A] [FaithfulSMul R A] [Field L] [Algebra A L] [IsFractionRing A L] [Algebra R L]
    [IsScalarTower R A L] : Algebra.FormallyEtale R L := by
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective R A))
  letI : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  haveI : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  haveI : CharZero (FractionRing R) := charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  haveI : Algebra.IsIntegral R A := inferInstance
  haveI : Algebra.IsAlgebraic R L := by
    have : Algebra.IsAlgebraic R A := inferInstance
    have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
    exact Algebra.IsAlgebraic.trans R A L
  haveI : Algebra.IsAlgebraic (FractionRing R) L := Algebra.IsAlgebraic.extendScalars (R := R) (IsFractionRing.injective R (FractionRing R))
  haveI : Algebra.IsSeparable (FractionRing R) L := inferInstance
  haveI : Algebra.FormallyEtale (FractionRing R) L := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale R (FractionRing R) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallyEtale.comp R (FractionRing R) L

theorem gen_etale_alg (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [FaithfulSMul R A] (g : A) (hg : g ≠ 0) :
    ∃ δ : R, δ ≠ 0 ∧ g ∣ algebraMap R A δ ∧ ∀ x, δ ∣ x → Algebra.Etale R (Localization.Away (algebraMap R A x)) := by
  haveI : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.IsEtaleAt R (⊥ : Ideal A) := by
    have hs : (⊥ : Ideal A).primeCompl = nonZeroDivisors A := Ideal.primeCompl_bot
    haveI : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
      unfold IsFractionRing; rw [← hs]; infer_instance
    letI : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
    exact frac_etale R A _
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hr⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.etaleLocus R A by assumption) Algebra.isOpen_etaleLocus
  have hr0 : r ≠ 0 := by simpa using hpr
  have hal : IsAlgebraic R (r * g) := (Algebra.IsIntegral.isIntegral (R := R) (r * g)).isAlgebraic
  obtain ⟨δ, hδ, hd⟩ := hal.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hr0 hg))
  refine ⟨δ, hδ, (Dvd.intro_left r rfl).trans hd, fun x hx => ?_⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.1 (fun p hp => hr ?_)
  have h1 : r ∣ algebraMap R A x := ((Dvd.intro g rfl).trans hd).trans (map_dvd _ hx)
  intro h2
  exact hp (Ideal.mem_of_dvd _ h1 h2)

theorem away_etale (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (x : R)
    [Algebra.Etale R (Localization.Away (algebraMap R A x))] :
    (Localization.awayMap (algebraMap R A) x).Etale := by
  letI : Algebra (Localization.Away x) (Localization.Away (algebraMap R A x)) :=
    (Localization.awayMap (algebraMap R A) x).toAlgebra
  haveI : IsScalarTower R (Localization.Away x) (Localization.Away (algebraMap R A x)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change _ = Localization.awayMap (algebraMap R A) x (algebraMap R _ r)
      simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
        ← IsScalarTower.algebraMap_apply]
  haveI : Algebra.Etale R (Localization.Away x) := Algebra.Etale.of_isLocalizationAway x
  have : Algebra.Etale (Localization.Away x) (Localization.Away (algebraMap R A x)) :=
    Algebra.Etale.of_restrictScalars R _ _
  exact (RingHom.etale_algebraMap).2 this

theorem gen_etale (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R] [CommRing A] [IsDomain A]
    (f : R →+* A) (hf : f.Finite) (hi : Function.Injective f) (g : A) (hg : g ≠ 0) :
    ∃ δ : R, δ ≠ 0 ∧ g ∣ f δ ∧ ∀ x, δ ∣ x → (Localization.awayMap f x).Etale := by
  letI : Algebra R A := f.toAlgebra
  haveI : Module.Finite R A := hf
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hi
  obtain ⟨δ, h0, h1, h2⟩ := gen_etale_alg R A g hg
  refine ⟨δ, h0, h1, fun x hx => ?_⟩
  haveI := h2 x hx
  exact away_etale R A x

theorem away_comp {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] (f : R →+* A) (S : R' →+* R)
    (hS : Function.Bijective S) (x : R') (h : (Localization.awayMap f (S x)).Etale) :
    (Localization.awayMap (f.comp S) x).Etale := by
  have e : Localization.awayMap (f.comp S) x = (Localization.awayMap f (S x)).comp (Localization.awayMap S x) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers x) (RingHom.ext fun r => ?_)
    simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  rw [e]
  refine RingHom.Etale.stableUnderComposition _ _ ?_ h
  exact RingHom.Etale.propertyIsLocal.localizationAwayPreserves S x _ _ (RingHom.Etale.of_bijective hS)

theorem fibre_bound (ι B : Type) [CommRing B] [Algebra ℂ B] (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hP : P.toRingHom.Finite) :
    ∃ D : ℕ, ∀ c : ι → ℂ, {χ : B →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : B →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D := by
  letI : Algebra (MvPolynomial ι ℂ) B := P.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial ι ℂ) B := hP
  obtain ⟨m, gens, hs⟩ := Module.Finite.exists_fin (R := MvPolynomial ι ℂ) (M := B)
  refine ⟨m, fun c => ?_⟩
  set F := {χ : B →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i} with hF
  have hev : ∀ (χ : F) (p : MvPolynomial ι ℂ), χ.1 (P p) = aeval c p := fun χ p => by
    have : (χ.1.comp P) = aeval c := MvPolynomial.algHom_ext fun i => by simpa using χ.2 i
    rw [← this]; rfl
  have hw : LinearIndependent ℂ (fun χ : F => (χ.1 : B → ℂ)) := by
    have h0 := linearIndependent_monoidHom B ℂ
    refine h0.comp (fun χ : F => (χ.1 : B →* ℂ)) fun a b h => ?_
    apply Subtype.ext
    ext y
    exact DFunLike.congr_fun h y
  have hv : LinearIndependent ℂ (fun (χ : F) (j : Fin m) => χ.1 (gens j)) := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a ha
    refine hw s a (funext fun y => ?_)
    have hy : y ∈ Submodule.span (MvPolynomial ι ℂ) (Set.range gens) := by rw [hs]; trivial
    have key : ∑ i ∈ s, a i * i.1 y = 0 := by
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨j, rfl⟩ := h
        simpa using congrFun ha j
      | zero => simp
      | add y z _ _ h1 h2 =>
        simp only [map_add, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
      | smul p y _ h1 =>
        have : ∀ i : F, i.1 (p • y) = aeval c p * i.1 y := fun i => by
          rw [Algebra.smul_def, map_mul, ← hev i p]; rfl
        simp only [this]
        rw [← mul_zero (aeval c p), ← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    simpa using key
  haveI : Finite F := hv.finite
  refine ⟨Set.toFinite F, ?_⟩
  haveI := Fintype.ofFinite F
  have := hv.fintype_card_le_finrank
  rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at this
  rwa [Nat.card_coe_set_eq] at this
end UniformisedCompactification.GenericEtaleMonic
end
end
section
open Polynomial MvPolynomial Ideal Nat RingHom List NoetherNormalization
noncomputable section
namespace UniformisedCompactification.GenericEtaleMonic
variable {k : Type*} [Field k] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) k)
variable (v w : Fin (n + 1) →₀ ℕ)
variable {f v} in
lemma lt_up (vlt : ∀ i, v i < 2 + f.totalDegree) : ∀ l ∈ ofFn v, l < 2 + f.totalDegree := by
  grind



lemma t1_comp_t1_neg (c : k) : (T1 f c).comp (T1 f (-c)) = AlgHom.id _ _ := by
  rw [comp_aeval, ← MvPolynomial.aeval_X_left]
  ext i v
  cases i using Fin.cases <;> simp

abbrev tEquiv := AlgEquiv.ofAlgHom (T1 f 1) (T1 f (-1))
  (t1_comp_t1_neg f 1) (by simpa using t1_comp_t1_neg f (-1))

lemma sum_r_mul_ne (vlt : ∀ i, v i < 2 + f.totalDegree) (wlt : ∀ i, w i < 2 + f.totalDegree) (ne : v ≠ w) :
    ∑ x : Fin (n + 1), (2 + f.totalDegree) ^ x.1 * v x ≠ ∑ x : Fin (n + 1), (2 + f.totalDegree) ^ x.1 * w x := by
  intro h
  refine ne <| Finsupp.ext <| congrFun <| ofFn_inj.mp ?_
  apply ofDigits_inj_of_len_eq (Nat.lt_add_right f.totalDegree one_lt_two)
    (by simp) (lt_up vlt) (lt_up wlt)
  simpa only [ofDigits_eq_sum_mapIdx, mapIdx_eq_ofFn, get_ofFn, length_ofFn,
    Fin.val_cast, mul_comm, sum_ofFn] using! h

lemma degreeOf_zero_t {a : k} (ha : a ≠ 0) : ((tEquiv f) (monomial v a)).degreeOf 0 =
    ∑ i : Fin (n + 1), (2 + f.totalDegree) ^ i.1 * v i := by
  rw [← natDegree_finSuccEquiv, monomial_eq, Finsupp.prod_pow v fun a ↦ X a]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, map_mul, map_prod, map_pow,
    AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X, if_pos, Fin.succ_ne_zero,
    ite_false, one_smul, map_add, finSuccEquiv_X_zero, finSuccEquiv_X_succ, algebraMap_eq]
  have h (i : Fin n) :
      (Polynomial.C (X (R := k) i) + Polynomial.X ^ ((2 + f.totalDegree) ^ i.succ.1)) ^ v i.succ ≠ 0 :=
    pow_ne_zero (v i.succ) (leadingCoeff_ne_zero.mp <| by simp [add_comm, leadingCoeff_X_pow_add_C])
  rw [natDegree_mul (by simp [ha]) (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr
    (fun i _ ↦ h i))), natDegree_mul (by simp) (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)),
    natDegree_prod _ _ (fun i _ ↦ h i), natDegree_finSuccEquiv, degreeOf_C]
  simpa only [natDegree_pow, zero_add, natDegree_X, mul_one, Fin.val_zero, pow_zero, one_mul,
    add_right_inj] using Finset.sum_congr rfl (fun i _ ↦ by
    rw [add_comm (Polynomial.C _), natDegree_X_pow_add_C, mul_comm])

lemma degreeOf_t_ne_of_ne (hv : v ∈ f.support) (hw : w ∈ f.support) (ne : v ≠ w) :
    (tEquiv f <| monomial v <| coeff v f).degreeOf 0 ≠
    (tEquiv f <| monomial w <| coeff w f).degreeOf 0 := by
  rw [degreeOf_zero_t _ _ <| mem_support_iff.mp hv, degreeOf_zero_t _ _ <| mem_support_iff.mp hw]
  refine sum_r_mul_ne f v w (fun i ↦ ?_) (fun i ↦ ?_) ne <;>
  exact lt_of_le_of_lt ((monomial_le_degreeOf i ‹_›).trans (degreeOf_le_totalDegree f i))
    (by lia)

lemma leadingCoeff_finSuccEquiv_t :
    (finSuccEquiv k n ((tEquiv f) ((monomial v) (coeff v f)))).leadingCoeff =
    algebraMap k _ (coeff v f) := by
  rw [monomial_eq, Finsupp.prod_fintype]
  · simp only [map_mul, map_prod, leadingCoeff_mul, leadingCoeff_prod]
    rw [AlgEquiv.ofAlgHom_apply, algHom_C, algebraMap_eq, finSuccEquiv_apply,
      eval₂Hom_C, coe_comp]
    simp only [AlgEquiv.ofAlgHom_apply, Function.comp_apply, leadingCoeff_C, map_pow,
      leadingCoeff_pow, algebraMap_eq]
    have : ∀ j, ((finSuccEquiv k n) ((T1 f) 1 (X j))).leadingCoeff = 1 := fun j ↦ by
      by_cases h : j = 0
      · simp [h, finSuccEquiv_apply]
      · simp only [aeval_eq_bind₁, bind₁_X_right, if_neg h, one_smul, map_add, map_pow]
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h
        simp [finSuccEquiv_X_succ, finSuccEquiv_X_zero, add_comm]
    simp only [this, one_pow, Finset.prod_const_one, mul_one]
  exact fun i ↦ pow_zero _

lemma T_leadingcoeff_isUnit (fne : f ≠ 0) :
    IsUnit (finSuccEquiv k n (tEquiv f f)).leadingCoeff := by
  obtain ⟨v, vin, vs⟩ := Finset.exists_max_image f.support
    (fun v ↦ (tEquiv f ((monomial v) (coeff v f))).degreeOf 0) (support_nonempty.mpr fne)
  set h := fun w ↦ (MvPolynomial.monomial w) (coeff w f)
  simp only [← natDegree_finSuccEquiv] at vs
  replace vs : ∀ x ∈ f.support \ {v}, (finSuccEquiv k n ((tEquiv f) (h x))).degree <
      (finSuccEquiv k n ((tEquiv f) (h v))).degree := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    apply degree_lt_degree <| lt_of_le_of_ne (vs x h1) ?_
    simpa only [natDegree_finSuccEquiv]
      using degreeOf_t_ne_of_ne f _ _ h1 vin <| ne_of_not_mem_cons h2
  have coeff : (finSuccEquiv k n ((tEquiv f) (h v + ∑ x ∈ f.support \ {v}, h x))).leadingCoeff =
      (finSuccEquiv k n ((tEquiv f) (h v))).leadingCoeff := by
    simp only [map_add, map_sum]
    rw [add_comm]
    apply leadingCoeff_add_of_degree_lt <| (lt_of_le_of_lt <| degree_sum_le _ _) ?_
    have h2 : h v ≠ 0 := by simpa [h] using mem_support_iff.mp vin
    replace h2 : (finSuccEquiv k n ((tEquiv f) (h v))) ≠ 0 := fun eq ↦ h2 <|
      by simpa only [map_eq_zero_iff _ (AlgEquiv.injective _)] using eq
    exact (Finset.sup_lt_iff <| Ne.bot_lt (fun x ↦ h2 <| degree_eq_bot.mp x)).mpr vs
  nth_rw 2 [← f.support_sum_monomial_coeff]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem vin h]
  rw [leadingCoeff_finSuccEquiv_t] at coeff
  simpa only [coeff, algebraMap_eq] using (mem_support_iff.mp vin).isUnit.map MvPolynomial.C

theorem exists_monic (fne : f ≠ 0) : ∃ (S : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k)
    (η : MvPolynomial (Fin (n + 1)) k), (finSuccEquiv k n η).Monic ∧ f ∣ S η := by
  obtain ⟨u, hu⟩ := T_leadingcoeff_isUnit f fne
  refine ⟨(tEquiv f).symm, (finSuccEquiv k n).symm (Polynomial.C (↑u⁻¹ : MvPolynomial (Fin n) k)) * tEquiv f f, ?_, ?_⟩
  · rw [map_mul, AlgEquiv.apply_symm_apply]
    refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [← hu]; exact u.inv_mul
  · rw [map_mul, AlgEquiv.symm_apply_apply]
    exact Dvd.intro_left _ rfl
end UniformisedCompactification.GenericEtaleMonic
end
end
section
open Topology MvPolynomial
open scoped ContDiff
noncomputable section
namespace UniformisedCompactification.KoecherMonicEquation

theorem dimH_image_le_of_holo {ι : Type} [Fintype ι] {e : ℕ} {O : Set (ι → ℂ)} {F : (ι → ℂ) → (Fin e → ℂ)}
    (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) : dimH (F '' O) ≤ dimH O := by
  classical
  have hc : ContDiffOn ℂ ∞ F O := by
    let L : (Fin (Fintype.card ι) → ℂ) ≃L[ℂ] (ι → ℂ) :=
      (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι)).toContinuousLinearEquiv
    rw [← L.contDiffOn_comp_iff]
    refine Complex.contDiffOn_infty_of_differentiableOn_pi (hO.preimage L.continuous) ?_
    exact hF.comp L.differentiable.differentiableOn fun x hx => hx
  refine dimH_image_le_of_locally_lipschitzOn fun x hx => ?_
  have h1 : ContDiffAt ℝ 1 F x :=
    ((hc.contDiffAt (hO.mem_nhds hx)).of_le (by exact_mod_cast le_top)).restrict_scalars ℝ
  obtain ⟨K, t, ht, hl⟩ := h1.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩

theorem no_cover {ι N : Type} [Fintype ι] [Countable N] {e : ℕ} (O : N → Set (ι → ℂ))
    (F : N → (ι → ℂ) → (Fin e → ℂ)) (hO : ∀ ν, IsOpen (O ν)) (hF : ∀ ν, DifferentiableOn ℂ (F ν) (O ν))
    (hc : Fintype.card ι < e) : ¬ ∀ c : Fin e → ℂ, ∃ ν, ∃ z ∈ O ν, F ν z = c := by
  intro h
  have hu : (Set.univ : Set (Fin e → ℂ)) = ⋃ ν, F ν '' O ν := by
    ext c; simpa using h c
  have h1 : dimH (Set.univ : Set (Fin e → ℂ)) ≤ ((Module.finrank ℝ (ι → ℂ) : ℕ) : ENNReal) := by
    rw [hu, dimH_iUnion]
    refine iSup_le fun ν => (dimH_image_le_of_holo (hO ν) (hF ν)).trans ?_
    exact (dimH_mono (Set.subset_univ _)).trans (Real.dimH_univ_eq_finrank _).le
  rw [Real.dimH_univ_eq_finrank] at h1
  have h2 : Module.finrank ℝ (Fin e → ℂ) ≤ Module.finrank ℝ (ι → ℂ) := by exact_mod_cast h1
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex] at h2
  simp at h2
  omega

theorem diff_eval {M : ℕ} (q : MvPolynomial (Fin M) ℂ) : Differentiable ℂ fun v : Fin M → ℂ => eval v q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.fun_mul (differentiable_apply i)
end UniformisedCompactification.KoecherMonicEquation
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification.KoecherMonicEquation

theorem char_over {e : ℕ} {E : Type} [CommRing E] [Algebra ℂ E] [Algebra.FiniteType ℂ E]
    (φ : MvPolynomial (Fin e) ℂ →ₐ[ℂ] E) (hi : Function.Injective φ) (hφ : φ.toRingHom.IsIntegral)
    (c : Fin e → ℂ) : ∃ χ : E →ₐ[ℂ] ℂ, ∀ i, χ (φ (X i)) = c i := by
  classical
  let ev : MvPolynomial (Fin e) ℂ →ₐ[ℂ] ℂ := aeval c
  have evs : Function.Surjective ev := fun z => ⟨C z, by simp [ev]⟩
  let m : Ideal (MvPolynomial (Fin e) ℂ) := RingHom.ker ev.toRingHom
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom evs
  algebraize [φ.toRingHom]
  have hb : RingHom.ker (algebraMap (MvPolynomial (Fin e) ℂ) E) ≤ m := by
    have : RingHom.ker (algebraMap (MvPolynomial (Fin e) ℂ) E) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).1 hi
    rw [this]; exact bot_le
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral m hb
  let _ : Field (E ⧸ Q) := Ideal.Quotient.field Q
  have hfin : Module.Finite ℂ (E ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ (E ⧸ Q)
  have hbij : Function.Bijective (algebraMap ℂ (E ⧸ Q)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eq : ℂ ≃ₐ[ℂ] (E ⧸ Q) := AlgEquiv.ofBijective (Algebra.ofId ℂ (E ⧸ Q)) hbij
  refine ⟨eq.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun i => ?_⟩
  have h1 : (X i - C (c i) : MvPolynomial (Fin e) ℂ) ∈ m := by
    simp [m, RingHom.mem_ker, ev]
  have h2 : φ (X i - C (c i)) ∈ Q := by
    have : (X i - C (c i) : MvPolynomial (Fin e) ℂ) ∈ Q.comap (algebraMap _ E) := hQc ▸ h1
    exact this
  have h3 : Ideal.Quotient.mk Q (φ (X i)) = algebraMap ℂ (E ⧸ Q) (c i) := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [this]
    simp [← MvPolynomial.algebraMap_eq]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [h3]
  exact eq.symm_apply_apply (c i)

theorem finSuccEquiv_rename_succ {e : ℕ} (g : MvPolynomial (Fin e) ℂ) :
    finSuccEquiv ℂ e (rename Fin.succ g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [rename_C]; simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem char_of_inj {e : ℕ} {D : Type} [CommRing D] [Algebra ℂ D]
    (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D) (hP : P.toRingHom.Finite) (J : Ideal D)
    (f : MvPolynomial (Fin (e + 1)) ℂ) (hf : (finSuccEquiv ℂ e f).Monic) (hfJ : P f ∈ J)
    (hinj : ∀ g, P (rename Fin.succ g) ∈ J → g = 0) (c : Fin e → ℂ) :
    ∃ χ : D →ₐ[ℂ] ℂ, (∀ x ∈ J, χ x = 0) ∧ ∀ i, χ (P (X i.succ)) = c i := by
  classical
  have hft : Algebra.FiniteType ℂ D := by
    have h1 : (algebraMap ℂ D).FiniteType := by
      have : algebraMap ℂ D = P.toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin (e + 1)) ℂ)) := by
        ext z; simp
      rw [this]
      exact hP.finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)
    exact RingHom.finiteType_algebraMap.1 h1
  let q := Ideal.Quotient.mkₐ ℂ J
  have qs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective ℂ J
  let φ : MvPolynomial (Fin e) ℂ →ₐ[ℂ] D ⧸ J := (q.comp P).comp (rename Fin.succ)
  have hi : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun g hg => hinj g ?_
    exact Ideal.Quotient.eq_zero_iff_mem.1 hg
  have : Algebra.FiniteType ℂ (D ⧸ J) := Algebra.FiniteType.of_surjective q qs
  have hint : φ.toRingHom.IsIntegral := by
    let F := finSuccEquiv ℂ e f
    let ψ : Polynomial (MvPolynomial (Fin e) ℂ) →+* D ⧸ J :=
      (q.comp P).toRingHom.comp (finSuccEquiv ℂ e).symm.toAlgHom.toRingHom
    have hψF : ∀ a ∈ Ideal.span {F}, ψ a = 0 := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      have h0 : ψ F = 0 := by
        have : q (P f) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hfJ
        simpa [ψ, F] using this
      rw [map_mul, h0, zero_mul]
    let L : AdjoinRoot F →+* D ⧸ J := Ideal.Quotient.lift (Ideal.span {F}) ψ hψF
    have hLψ : L.comp (AdjoinRoot.mk F) = ψ := by
      exact RingHom.ext fun x => Ideal.Quotient.lift_mk (Ideal.span {F}) ψ hψF
    have hqP : (q.comp P).toRingHom.IsIntegral := by
      refine RingHom.IsIntegral.trans P.toRingHom q.toRingHom hP.to_isIntegral ?_
      exact RingHom.isIntegral_of_surjective _ qs
    have hψ : ψ.IsIntegral := by
      refine RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ ?_) hqP
      exact (finSuccEquiv ℂ e).symm.surjective
    have hL : L.IsIntegral := RingHom.IsIntegral.tower_top (AdjoinRoot.mk F) L (hLψ ▸ hψ)
    have := hf.finite_adjoinRoot
    have hof : (AdjoinRoot.of F).IsIntegral := by
      have : (algebraMap (MvPolynomial (Fin e) ℂ) (AdjoinRoot F)).IsIntegral := algebraMap_isIntegral_iff.2 inferInstance
      exact this
    have he : φ.toRingHom = L.comp (AdjoinRoot.of F) := by
      refine RingHom.ext fun g => ?_
      have h1 : (finSuccEquiv ℂ e).symm (Polynomial.C g) = rename Fin.succ g := by
        rw [← finSuccEquiv_rename_succ, AlgEquiv.symm_apply_apply]
      have h2 : L (AdjoinRoot.of F g) = ψ (Polynomial.C g) :=
        Ideal.Quotient.lift_mk (Ideal.span {F}) ψ hψF
      rw [RingHom.comp_apply, h2]
      simp [ψ, φ, h1]
    rw [he]
    exact RingHom.IsIntegral.trans _ _ hof hL
  obtain ⟨χ, hχ⟩ := char_over φ hi hint c
  refine ⟨χ.comp q, fun x hx => ?_, fun i => ?_⟩
  · have : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
    simp [this]
  · have := hχ i
    simpa [φ] using this
end UniformisedCompactification.KoecherMonicEquation
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification.KoecherMonicEquation

theorem adapted {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] {M : ℕ}
    (θ : MvPolynomial (Fin M) ℂ →ₐ[ℂ] D) (hθ : θ.toRingHom.Finite) (J : Ideal D) (hJ : J ≠ ⊥)
    {ι N : Type} [Fintype ι] [Countable N] (O : N → Set (ι → ℂ)) (ψ : N → (ι → ℂ) → Fin M → ℂ)
    (hψ : ∀ ν, IsOpen (O ν) ∧ DifferentiableOn ℂ (ψ ν) (O ν))
    (hcov : ∀ χ : D →ₐ[ℂ] ℂ, (∀ x ∈ J, χ x = 0) → ∃ ν, ∃ z ∈ O ν, ∀ j, χ (θ (X j)) = ψ ν z j)
    (hdim : ((Fintype.card ι + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ D) :
    ∃ (e : ℕ) (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D) (f : MvPolynomial (Fin (e + 1)) ℂ)
      (g : MvPolynomial (Fin e) ℂ), Function.Injective P ∧ P.toRingHom.Finite ∧
      (finSuccEquiv ℂ e f).Monic ∧ g ≠ 0 ∧ P f ∈ J ∧ P (rename Fin.succ g) ∈ J := by
  classical
  let A : Subalgebra ℂ D := θ.range
  have hAft : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
  obtain ⟨s, g, gi, gf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let P0 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] D := A.val.comp g
  have P0i : Function.Injective P0 := Subtype.val_injective.comp gi
  have hval : A.val.toRingHom.Finite := by
    have : θ.toRingHom = A.val.toRingHom.comp θ.rangeRestrict.toRingHom := by
      ext <;> simp
    rw [this] at hθ
    exact RingHom.Finite.of_comp_finite hθ
  have P0f : P0.toRingHom.Finite := RingHom.Finite.comp (g := A.val.toRingHom) (f := g.toRingHom) hval gf
  have P0r : ∀ t, ∃ q, P0 t = θ q := fun t => by
    obtain ⟨q, hq⟩ := (g t).2
    exact ⟨q, hq.symm⟩
  have hs : Fintype.card ι + 2 ≤ s := by
    let T : Set D := Set.range fun i => P0 (X i)
    let P1 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] Algebra.adjoin ℂ T :=
      aeval fun i => ⟨P0 (X i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have h1 : P0.toRingHom = (Algebra.adjoin ℂ T).val.toRingHom.comp P1.toRingHom := by
      ext <;> simp [P1]
    have h2 : (Algebra.adjoin ℂ T).val.toRingHom.Finite := by
      have h0 := P0f
      rw [h1] at h0
      exact RingHom.Finite.of_comp_finite h0
    have h3 : Module.Finite (Algebra.adjoin ℂ T) D := RingHom.finite_algebraMap.1 h2
    have h5 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ T
    have h6 : Cardinal.mk T ≤ (s : Cardinal) := by
      simpa using Cardinal.mk_range_le (f := fun i : Fin s => P0 (X i))
    exact_mod_cast hdim.trans (h5.trans h6)
  have ht : ∃ t : MvPolynomial (Fin s) ℂ, t ≠ 0 ∧ P0 t ∈ J := by
    obtain ⟨x, xJ, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    algebraize [P0.toRingHom]
    have h1 := Ideal.comap_ne_bot_of_integral_mem x0 xJ (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) ℂ) x)
    obtain ⟨t, tJ, t0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    exact ⟨t, t0, tJ⟩
  obtain ⟨t, t0, tJ⟩ := ht
  obtain ⟨e, rfl⟩ : ∃ e, s = e + 1 := ⟨s - 1, by omega⟩
  obtain ⟨S, f, fm, fd⟩ := GenericEtaleMonic.exists_monic t t0
  let P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D := P0.comp S.toAlgHom
  have Pi : Function.Injective P := P0i.comp S.injective
  have Pf : P.toRingHom.Finite := by
    refine RingHom.Finite.comp (g := P0.toRingHom) (f := S.toAlgHom.toRingHom) P0f ?_
    exact RingHom.Finite.of_surjective _ S.surjective
  have fJ : P f ∈ J := by
    obtain ⟨u, hu⟩ := fd
    change P0 (S f) ∈ J
    rw [hu, map_mul]
    exact J.mul_mem_right _ tJ
  by_contra hno
  have hinj : ∀ g', P (rename Fin.succ g') ∈ J → g' = 0 := fun g' hg' => by
    by_contra h0
    exact hno ⟨e, P, f, g', Pi, Pf, fm, h0, fJ, hg'⟩
  choose q hq using fun i : Fin e => P0r (S (X i.succ))
  let F : N → (ι → ℂ) → (Fin e → ℂ) := fun ν w i => eval (ψ ν w) (q i)
  refine no_cover O F (fun ν => (hψ ν).1) (fun ν => ?_) (by omega) fun c => ?_
  · refine differentiableOn_pi.2 fun i => ?_
    exact (diff_eval (q i)).comp_differentiableOn (hψ ν).2
  · obtain ⟨χ, hχ, hc⟩ := char_of_inj P Pf J f fm fJ hinj c
    obtain ⟨ν, z, hz, hj⟩ := hcov χ hχ
    refine ⟨ν, z, hz, funext fun i => ?_⟩
    have h1 : χ (θ (q i)) = eval (ψ ν z) (q i) := by
      have : (χ.comp θ) = aeval (ψ ν z) := by
        ext j; simpa using hj j
      have h2 := congrArg (fun h => h (q i)) (congrArg DFunLike.coe this)
      simpa [aeval_eq_eval] using h2
    have h3 : χ (P (X i.succ)) = χ (θ (q i)) := by
      change χ (P0 (S (X i.succ))) = _
      rw [hq i]
    exact (h1.symm.trans h3.symm).trans (hc i)
end UniformisedCompactification.KoecherMonicEquation
end
end
