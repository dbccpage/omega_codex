import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
set_option autoImplicit false
open Filter Topology
open scoped Classical nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open DworkFamily.St (Ql)

theorem closure_props (R A : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A] (hinj : Function.Injective (algebraMap R A)) :
    Module.Finite R (integralClosure A (FractionRing A)) ∧ IsIntegrallyClosed (integralClosure A (FractionRing A)) := by
  refine ⟨?_, integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)⟩
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  haveI : FaithfulSMul R (FractionRing A) := (faithfulSMul_iff_algebraMap_injective R _).2 (by
    rw [IsScalarTower.algebraMap_eq R A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp hinj)
  letI : Algebra (FractionRing R) (FractionRing A) := FractionRing.liftAlgebra R _
  haveI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  haveI : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (FractionRing A) := inferInstance
  haveI : FiniteDimensional (FractionRing R) (FractionRing A) := Module.Finite.of_isLocalization R A R⁰
  haveI : IsScalarTower R A (integralClosure A (FractionRing A)) := inferInstance
  haveI : CharZero (FractionRing R) := charZero_of_injective_algebraMap (IsFractionRing.injective R _)
  haveI : IsIntegralClosure (integralClosure A (FractionRing A)) R (FractionRing A) :=
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := fun {x} => ⟨fun h => ⟨⟨x, h.tower_top⟩, rfl⟩, by
        rintro ⟨y, rfl⟩; exact isIntegral_trans (R := R) _ y.2⟩ }
  exact IsIntegralClosure.finite R (FractionRing R) (FractionRing A) (integralClosure A (FractionRing A))

theorem lift_unique {A T L : Type} [CommRing A] [CommRing T] [Algebra A T] [Field L] (y : A →+* L) (a : A) (ha : y a ≠ 0)
    (h : Function.Bijective (Localization.awayMap (algebraMap A T) a)) :
    ∃! x : T →+* L, x.comp (algebraMap A T) = y := by
  let E := RingEquiv.ofBijective _ h
  let g : Localization.Away a →+* L := IsLocalization.Away.lift (S := Localization.Away a) a (isUnit_iff_ne_zero.2 ha)
  let x : T →+* L := (g.comp E.symm.toRingHom).comp (algebraMap T (Localization.Away (algebraMap A T a)))
  have hc : ∀ b, algebraMap T (Localization.Away (algebraMap A T a)) (algebraMap A T b) =
      E (algebraMap A (Localization.Away a) b) := fun b => by
    simp [E, Localization.awayMap, IsLocalization.Away.map]
  refine ⟨x, RingHom.ext fun b => ?_, fun x' hx' => ?_⟩
  · show g (E.symm _) = _
    rw [hc, E.symm_apply_apply]
    exact IsLocalization.Away.lift_eq a _ b
  · have hu : IsUnit (x' (algebraMap A T a)) := by
      rw [show x' (algebraMap A T a) = y a from RingHom.congr_fun hx' a]; exact isUnit_iff_ne_zero.2 ha
    let x'' : Localization.Away (algebraMap A T a) →+* L := IsLocalization.Away.lift (S := Localization.Away (algebraMap A T a)) (algebraMap A T a) hu
    have : x''.comp E.toRingHom = g := IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun b => by
      show x'' (E _) = g _
      rw [← hc, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      exact RingHom.congr_fun hx' b)
    refine RingHom.ext fun t => ?_
    show x' t = g (E.symm _)
    rw [← this, ← IsLocalization.Away.lift_eq (S := Localization.Away (algebraMap A T a)) (algebraMap A T a) hu t]
    show _ = x'' (E (E.symm _))
    rw [E.apply_symm_apply]

theorem ne_zero_of_ext {A L : Type} [CommRing A] [IsDomain A] [Field L] (h : integralClosure A (FractionRing A))
    (hh : h ≠ 0) : ∃ u : A, u ≠ 0 ∧ ∀ x : integralClosure A (FractionRing A) →+* L, x (algebraMap A _ u) ≠ 0 → x h ≠ 0 := by
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj A⁰ (h : FractionRing A)
  have hv : (h * algebraMap A (integralClosure A (FractionRing A)) v) = algebraMap A _ u := Subtype.ext huv
  refine ⟨u, fun hu => ?_, fun x hx h0 => hx ?_⟩
  · rw [hu, map_zero] at hv
    rcases mul_eq_zero.1 hv with h1 | h1
    · exact hh h1
    · exact nonZeroDivisors.ne_zero v.2 ((FaithfulSMul.algebraMap_injective A _) (h1.trans (map_zero _).symm))
  · rw [← hv, map_mul, h0, zero_mul]

variable {B : ArtinGalois.Fam.Base}

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → Ql B.p) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (um _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem int_le {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (x : T →+* Ql B.p)
    (hR : ∀ r, ‖x (algebraMap R T r)‖ ≤ 1) (a : T) (ha : IsIntegral R a) : ‖x a‖ ≤ 1 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨P, hP, he⟩ := ha
  have h0 : x a ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, x (algebraMap R T (P.coeff i)) * x a ^ i = 0 := by
    have := congrArg x he
    rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero, Finset.sum_range_succ, hP.coeff_natDegree] at this
    simpa [add_comm, map_mul, map_pow] using this
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · simp [hd] at h0
  have h1 : ‖∑ i ∈ Finset.range P.natDegree, x (algebraMap R T (P.coeff i)) * x a ^ i‖ ≤ ‖x a‖ ^ (P.natDegree - 1) := by
    refine sum_le _ _ (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) (hR _)).trans (pow_le_pow_right₀ hgt.le ?_)
    have := Finset.mem_range.1 hi
    omega
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_pow] at h1
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hgt (by omega)))

theorem small_iff {R T : Type} [CommRing R] [IsLocalRing R] [CommRing T] [IsLocalRing T] [Algebra R T]
    [Algebra.IsIntegral R T] (x : T →+* Ql B.p) (hR : ∀ r, ‖x (algebraMap R T r)‖ ≤ 1)
    (hm : ∀ r, ¬ IsUnit r → ‖x (algebraMap R T r)‖ < 1) (a : T) : ¬ IsUnit a ↔ ‖x a‖ < 1 := by
  have hle : ∀ b, ‖x b‖ ≤ 1 := fun b => int_le x hR b (Algebra.IsIntegral.isIntegral b)
  let Q : Ideal T :=
    { carrier := {b | ‖x b‖ < 1}
      add_mem' := fun {b b'} hb hb' => by
        show ‖x (b + b')‖ < 1
        rw [map_add]; exact (um _ _).trans_lt (max_lt hb hb')
      zero_mem' := by simp
      smul_mem' := fun b b' hb' => by
        show ‖x (b * b')‖ < 1
        rw [map_mul, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hle b)) hb' }
  haveI : Q.IsPrime := by
    refine ⟨fun h => by simpa [Q] using (Ideal.eq_top_iff_one Q).1 h, fun {b b'} h => ?_⟩
    by_contra hn
    rw [not_or] at hn
    have h1 : ‖x b‖ = 1 := le_antisymm (hle b) (not_lt.1 hn.1)
    have h2 : ‖x b'‖ = 1 := le_antisymm (hle b') (not_lt.1 hn.2)
    change ‖x (b * b')‖ < 1 at h
    rw [map_mul, norm_mul, h1, h2] at h
    norm_num at h
  have hc : Q.comap (algebraMap R T) = IsLocalRing.maximalIdeal R :=
    le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) fun r hr => hm r hr
  have hmax : Q.IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (by rw [hc]; infer_instance)
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hmax]
  exact Iff.rfl

end ArtinGaloisProofs.AnchorFamilyExistence
