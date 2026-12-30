import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Gln.ForMathlib.Compatibility.Declarations
import Mathlib.RingTheory.Ideal.GoingUp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.NonfinitePlaceExistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.NonfinitePlaceOrder
section
namespace FermatProofs.S_AlgebraicCurve_Place_exists_comap_eq_toValuationSubring

set_option autoImplicit false

open IsDedekindDomain

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Place.coe_algebraMap Place.ofHeightOneSpectrum Place.ofHeightOneSpectrum_toValuationSubring"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext coe_algebraMap ofHeightOneSpectrum ofHeightOneSpectrum_toValuationSubring toValuationSubring"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

theorem rowMain (v : Place K F) :
    ∃ w : Place K F', w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring := by
  classical

  let A : Type _ := v.toValuationSubring
  letI : Algebra A F' := ((algebraMap F F').comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F F' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  let C : Type _ := integralClosure A F'
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain A F F'
  haveI : IsFractionRing C F' := integralClosure.isFractionRing_of_finite_extension F F'
  letI : Algebra K C := ((algebraMap A C).comp (algebraMap K A)).toAlgebra
  have hAC : ∀ a : A, algebraMap C F' (algebraMap A C a) = algebraMap F F' (a : F) := fun a => rfl
  haveI : IsScalarTower K C F' := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap K F' a = algebraMap C F' (algebraMap A C (algebraMap K A a))
    rw [hAC, Place.coe_algebraMap, ← IsScalarTower.algebraMap_apply])

  have hinj : Function.Injective (algebraMap A C) := by
    intro a b h
    have h' := congrArg (algebraMap C F') h
    rw [hAC, hAC] at h'
    exact Subtype.ext ((algebraMap F F').injective h')
  obtain ⟨P, hPmax, hP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := C)
    (IsLocalRing.maximalIdeal A) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply IsDiscreteValuationRing.not_a_field A
    rw [← hP, hbot, Ideal.comap_bot_of_injective _ hinj]
  let w₀ : HeightOneSpectrum C := ⟨P, hPmax.isPrime, hPne⟩
  refine ⟨Place.ofHeightOneSpectrum (K := K) w₀, ?_⟩
  ext f
  rw [ValuationSubring.mem_comap, Place.ofHeightOneSpectrum_toValuationSubring,
    Valuation.mem_valuationSubring_iff]
  constructor
  · intro hle
    by_contra hfA
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hfA (zero_mem _)
    have hinvA : f⁻¹ ∈ v.toValuationSubring :=
      (v.toValuationSubring.mem_or_inv_mem f).resolve_left hfA

    have hnu : (⟨f⁻¹, hinvA⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      have hb' : f⁻¹ * (b : F) = 1 := by simpa [Subtype.ext_iff] using hb
      have hbf : (b : F) = f := by
        have := congrArg (fun z => f * z) hb'
        simpa [← mul_assoc, mul_inv_cancel₀ hf0] using this
      exact hfA (hbf ▸ b.2)
    have hP' : algebraMap A C ⟨f⁻¹, hinvA⟩ ∈ P := by
      rw [← Ideal.mem_comap, hP]
      exact hnu
    have hlt : w₀.valuation F' (algebraMap F F' f⁻¹) < 1 := by
      rw [show algebraMap F F' f⁻¹ = algebraMap C F' (algebraMap A C ⟨f⁻¹, hinvA⟩) from
        (hAC ⟨f⁻¹, hinvA⟩).symm]
      exact (w₀.valuation_lt_one_iff_mem _).mpr hP'
    rw [map_inv₀, map_inv₀] at hlt
    have hx0 : w₀.valuation F' (algebraMap F F' f) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hf0)
    have : 1 < w₀.valuation F' (algebraMap F F' f) := (inv_lt_one₀ (zero_lt_iff.mpr hx0)).mp hlt
    exact absurd hle (not_le.mpr this)
  · intro hfA
    rw [show algebraMap F F' f = algebraMap C F' (algebraMap A C ⟨f, hfA⟩) from (hAC ⟨f, hfA⟩).symm]
    exact w₀.valuation_le_one _

end AlgebraicCurve.Place

open _root_.AlgebraicCurve _root_.FermatProofs.S_AlgebraicCurve_Place_exists_comap_eq_toValuationSubring.AlgebraicCurve in
theorem solution {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (v : Place K F) :
    ∃ w : Place K F', w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring :=
  AlgebraicCurve.Place.rowMain v
end S_AlgebraicCurve_Place_exists_comap_eq_toValuationSubring
end FermatProofs
end
section

open AlgebraicCurve
theorem AlgebraicCurve.Place.exists_comap_eq_toValuationSubring {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (v : Place K F) : ∃ w : Place K F', w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_exists_comap_eq_toValuationSubring.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_Place_exists_ord_algebraMap_eq_mul_ord

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow toValuationSubring"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem' {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

p2m_export "AlgebraicCurve.Place" "ord_nonneg_of_mem'"
private theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg' {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  rw [hu, show v.ord f = (((v.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm,
    zpow_natCast]
  exact mul_mem (u : v.toValuationSubring).2 (pow_mem (π : v.toValuationSubring).2 _)

p2m_export "AlgebraicCurve.Place" "mem_of_ord_nonneg'"
private theorem mem_iff_ord_nonneg' {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f :=
  ⟨v.ord_nonneg_of_mem', v.mem_of_ord_nonneg' hf⟩

private theorem exists_ord_pos_mem' : ∃ f : F, f ≠ 0 ∧ 0 < v.ord f ∧ f ∈ v.toValuationSubring := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  refine ⟨(π : F), ?_, ?_, π.2⟩
  · simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  · rw [v.ord_coe_irreducible hπ]
    exact one_pos

end SinglePlace

section Fiber

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']

theorem rowMain (w : Place K F') (v : Place K F)
    (hv : v.toValuationSubring = w.toValuationSubring.comap (algebraMap F F')) :
    ∃ e : ℕ, 0 < e ∧ ∀ f : F, w.ord (algebraMap F F' f) = e * v.ord f := by

  have hmem : ∀ {f : F}, f ∈ v.toValuationSubring → algebraMap F F' f ∈ w.toValuationSubring :=
    fun {f} h => by
      rw [hv] at h
      exact (ValuationSubring.mem_comap).mp h
  have hmem' : ∀ {f : F}, algebraMap F F' f ∈ w.toValuationSubring → f ∈ v.toValuationSubring :=
    fun {f} h => by
      rw [hv]
      exact (ValuationSubring.mem_comap).mpr h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hπF : (π : F) ≠ 0 := by
    simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  have hπF' : algebraMap F F' (π : F) ≠ 0 := by simpa using hπF

  have he0 : 0 ≤ w.ord (algebraMap F F' (π : F)) := w.ord_nonneg_of_mem' (hmem π.2)
  have hepos : 0 < w.ord (algebraMap F F' (π : F)) := by
    rcases eq_or_lt_of_le he0 with h0 | h
    · exfalso
      have hinv : (algebraMap F F' (π : F))⁻¹ ∈ w.toValuationSubring :=
        w.mem_of_ord_nonneg' (inv_ne_zero hπF') (by rw [w.ord_inv, ← h0, neg_zero])
      have hinv' : (π : F)⁻¹ ∈ v.toValuationSubring := hmem' (by rwa [map_inv₀])
      have h1 := v.ord_nonneg_of_mem' hinv'
      rw [v.ord_inv, v.ord_coe_irreducible hπ] at h1
      omega
    · exact h

  have hunit : ∀ u : v.toValuationSubringˣ,
      w.ord (algebraMap F F' ((u : v.toValuationSubring) : F)) = 0 := by
    intro u
    have h1 : 0 ≤ w.ord (algebraMap F F' ((u : v.toValuationSubring) : F)) :=
      w.ord_nonneg_of_mem' (hmem (u : v.toValuationSubring).2)
    have h2 : 0 ≤ w.ord (algebraMap F F' ((↑(u⁻¹) : v.toValuationSubring) : F)) :=
      w.ord_nonneg_of_mem' (hmem (↑(u⁻¹) : v.toValuationSubring).2)
    have hu0 : ((u : v.toValuationSubring) : F) ≠ 0 := by
      simp [ne_eq, ZeroMemClass.coe_eq_zero]
    have hu0' : ((↑(u⁻¹) : v.toValuationSubring) : F) ≠ 0 := by
      simp [ne_eq, ZeroMemClass.coe_eq_zero]
    have hprod : ((u : v.toValuationSubring) : F) * ((↑(u⁻¹) : v.toValuationSubring) : F) = 1 := by
      have := u.mul_inv
      rw [Subtype.ext_iff] at this
      push_cast at this
      exact this
    have hsum : w.ord (algebraMap F F' ((u : v.toValuationSubring) : F))
        + w.ord (algebraMap F F' ((↑(u⁻¹) : v.toValuationSubring) : F)) = 0 := by
      rw [← w.ord_mul ((map_ne_zero (algebraMap F F')).mpr hu0)
        ((map_ne_zero (algebraMap F F')).mpr hu0'), ← map_mul, hprod, map_one, w.ord_one]
    omega
  refine ⟨(w.ord (algebraMap F F' (π : F))).toNat, by omega, fun f => ?_⟩
  rw [Int.toNat_of_nonneg he0]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  have hu0 : ((u : v.toValuationSubring) : F) ≠ 0 := by
    simp [ne_eq, ZeroMemClass.coe_eq_zero]
  conv_lhs => rw [hu]
  rw [map_mul, map_zpow₀, w.ord_mul ((map_ne_zero (algebraMap F F')).mpr hu0) (zpow_ne_zero _ hπF'),
    hunit u, zero_add, w.ord_zpow, mul_comm]

end Fiber

end Place

end AlgebraicCurve

end

open _root_.AlgebraicCurve _root_.FermatProofs.S_AlgebraicCurve_Place_exists_ord_algebraMap_eq_mul_ord.AlgebraicCurve in
theorem solution {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] (w : Place K F') (v : Place K F) (hv : v.toValuationSubring = w.toValuationSubring.comap (algebraMap F F')) :
    ∃ e : ℕ, 0 < e ∧ ∀ f : F, w.ord (algebraMap F F' f) = e * v.ord f :=
  AlgebraicCurve.Place.rowMain w v hv
end S_AlgebraicCurve_Place_exists_ord_algebraMap_eq_mul_ord
end FermatProofs
end
section

open AlgebraicCurve
theorem AlgebraicCurve.Place.exists_ord_algebraMap_eq_mul_ord {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] (w : Place K F') (v : Place K F) (hv : v.toValuationSubring = w.toValuationSubring.comap (algebraMap F F')) : ∃ e : ℕ, 0 < e ∧ ∀ f : F, w.ord (algebraMap F F' f) = e * v.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_exists_ord_algebraMap_eq_mul_ord.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_Place_exists_ord_neg_of_transcendental
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

open AlgebraicCurve
open scoped nonZeroDivisors

theorem solution {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] (x : F) (hx : Transcendental K x) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] : ∃ v : Place K F, v.ord x < 0 := by
  classical

  have hinj : Function.Injective (Polynomial.aeval x : Polynomial K →ₐ[K] F) :=
    transcendental_iff_injective.mp hx
  have hφ : (Polynomial K)⁰ ≤ F⁰.comap (Polynomial.aeval x : Polynomial K →ₐ[K] F) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    exact fun h => hp (hinj (by rw [h, map_zero]))
  set ψ : RatFunc K →ₐ[K] F := RatFunc.liftAlgHom (Polynomial.aeval x) hφ with hψ_def
  have hψX : ψ RatFunc.X = x := by
    rw [hψ_def, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, Polynomial.aeval_X,
      map_one, div_one]
  letI : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm

  have le_preimage_slice_box : IntermediateField.adjoin K ({x} : Set F) ≤ ψ.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨RatFunc.X, hψX⟩)
  haveI : Module.Finite (RatFunc K) F := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp
      (inferInstance : Module.Finite (IntermediateField.adjoin K ({x} : Set F)) F)
    refine Module.finite_def.mpr ⟨s, ?_⟩
    rw [eq_top_iff]
    rintro f -
    have hf : f ∈ Submodule.span (IntermediateField.adjoin K ({x} : Set F)) (s : Set F) := by
      rw [hs]; trivial
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact Submodule.zero_mem _
    | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
    | smul e g _ hg =>
      obtain ⟨r, hr⟩ := le_preimage_slice_box e.2
      have hsm : e • g = r • g := by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        have he' : algebraMap (IntermediateField.adjoin K ({x} : Set F)) F e = (e : F) := rfl
        rw [he', ← hr]
      rw [hsm]
      exact Submodule.smul_mem _ r hg

  haveI : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  haveI : Algebra.IsAlgebraic (RatFunc K) F := Algebra.IsAlgebraic.of_finite (RatFunc K) F
  haveI : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField

  obtain ⟨vinf, hvinf⟩ :=
    AlgebraicCurve.RationalFunctionField.exists_forall_ne_ofHeightOneSpectrum (K := K)
  obtain ⟨w, hw⟩ := AlgebraicCurve.Place.exists_comap_eq_toValuationSubring (F' := F) vinf
  obtain ⟨e, he0, htrans⟩ :=
    AlgebraicCurve.Place.exists_ord_algebraMap_eq_mul_ord w vinf hw.symm
  refine ⟨w, ?_⟩
  have hX := htrans RatFunc.X
  have hordX : vinf.ord RatFunc.X = -1 := by
    rw [AlgebraicCurve.RationalFunctionField.ord_eq_neg_intDegree_of_forall_ne_ofHeightOneSpectrum
      vinf hvinf RatFunc.X_ne_zero, RatFunc.intDegree_X]
  have hmapX : algebraMap (RatFunc K) F RatFunc.X = x := by
    rw [RingHom.algebraMap_toAlgebra]
    exact hψX
  rw [hmapX, hordX] at hX
  rw [hX, mul_neg_one, Left.neg_neg_iff]
  exact_mod_cast he0
end S_AlgebraicCurve_Place_exists_ord_neg_of_transcendental
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

open AlgebraicCurve
theorem AlgebraicCurve.Place.exists_ord_neg_of_transcendental {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] (x : F) (hx : Transcendental K x) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] : ∃ v : Place K F, v.ord x < 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_exists_ord_neg_of_transcendental.solution
end
