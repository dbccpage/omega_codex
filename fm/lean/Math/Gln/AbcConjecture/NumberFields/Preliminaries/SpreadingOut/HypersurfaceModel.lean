module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

namespace SmoothFamily

open Polynomial

private lemma exists_monic_primitive (D R : Type*) [CommRing D] [IsDomain D] [CharZero D]
    [CommRing R] [IsDomain R] [Algebra D R] [FaithfulSMul D R] [Algebra.IsAlgebraic D R]
    [Algebra.FiniteType D R] :
    ∃ (F : D[X]) (y : R) (g : D), F.Monic ∧ g ≠ 0 ∧ aeval y F = 0 ∧
      (∀ p : D[X], aeval y p = 0 → F ∣ p) ∧
      ∀ r : R, ∃ m : ℕ, algebraMap D R g ^ m * r ∈ Algebra.adjoin D {y} := by
  classical
  let K := FractionRing D
  let E := FractionRing R
  have hRE : Function.Injective (algebraMap R E) := IsFractionRing.injective R E
  have hDK : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have : FaithfulSMul D E := (faithfulSMul_iff_algebraMap_injective D E).mpr <| by
    rw [IsScalarTower.algebraMap_eq D R E]
    exact hRE.comp (FaithfulSMul.algebraMap_injective D R)
  let : Algebra K E := FractionRing.liftAlgebra D E
  have : CharZero K := charZero_of_injective_algebraMap hDK
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := D) (A := R)
  have hint : ∀ r : R, IsIntegral K (algebraMap R E r) := fun r =>
    (((Algebra.IsAlgebraic.isAlgebraic (R := D) r).algebraMap (A := E)).extendScalars
      hDK).isIntegral
  let L : IntermediateField K E := IntermediateField.adjoin K (algebraMap R E '' (s : Set R))
  have : Finite (algebraMap R E '' (s : Set R)) := (s.finite_toSet.image _).to_subtype
  have hIsLocallyFiniteVector : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun z hz => by obtain ⟨r, -, rfl⟩ := hz; exact hint r)
  have hRL : ∀ r : R, algebraMap R E r ∈ L := by
    intro r
    have hr : r ∈ Algebra.adjoin D (s : Set R) := hs ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | algebraMap d =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply D K E]
      exact L.algebraMap_mem _
    | add x z _ _ hx hz => rw [map_add]; exact L.add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact L.mul_mem hx hz
  have hLtop : L = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    exact L.div_mem (hRL a) (hRL b)
  have : FiniteDimensional K E := by
    have h : FiniteDimensional K (⊤ : IntermediateField K E) := hLtop ▸ hIsLocallyFiniteVector
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K E
  have hdeg : ∀ z : E, IntermediateField.adjoin K {z} = ⊤ →
      (minpoly K z).natDegree = Module.finrank K E := fun z hz => by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K z), hz,
      IntermediateField.finrank_top']
  have exists_pow_mul_mem₂ : ∀ (z : E) (d : D), d ≠ 0 → IntermediateField.adjoin K {z} = ⊤ →
      IntermediateField.adjoin K {algebraMap D E d * z} = ⊤ := by
    intro z d hd hz
    rw [eq_top_iff, ← hz, IntermediateField.adjoin_simple_le_iff]
    have hd' : algebraMap D E d ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D E)).mpr hd
    have hmem : algebraMap D E d ∈ IntermediateField.adjoin K {algebraMap D E d * z} := by
      rw [IsScalarTower.algebraMap_apply D K E]
      exact IntermediateField.algebraMap_mem _ _
    have := IntermediateField.div_mem _
      (IntermediateField.mem_adjoin_simple_self K (algebraMap D E d * z)) hmem
    rwa [mul_div_cancel_left₀ _ hd'] at this
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) θ
  obtain ⟨d, hd, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := D) b).exists_nonzero_dvd hb
  have hb0 : algebraMap R E b ≠ 0 := (map_ne_zero_iff _ hRE).mpr (nonZeroDivisors.ne_zero hb)
  have hy0 : algebraMap R E (a * c) = algebraMap D E d * θ := by
    rw [← hab, IsScalarTower.algebraMap_apply D R E, hc, map_mul, map_mul]
    rw [mul_comm (algebraMap R E b), mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hb0]
    exact mul_comm _ _
  have hadjoinEqTop : IntermediateField.adjoin K {algebraMap R E (a * c)} = ⊤ :=
    hy0 ▸ exists_pow_mul_mem₂ θ d hd hθ
  set f := minpoly K (algebraMap R E (a * c)) with hf_def
  obtain ⟨e, he, hfe⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) f
  set f' := IsLocalization.integerNormalization (nonZeroDivisors D) f with hf'_def
  have hf0 : f ≠ 0 := minpoly.ne_zero (hint _)
  have he0 : algebraMap D K e ≠ 0 := (map_ne_zero_iff _ hDK).mpr (nonZeroDivisors.ne_zero he)
  have hfe' : f'.map (algebraMap D K) = C (algebraMap D K e) * f := by
    rw [hfe, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hf'0 : f' ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hfe'
    exact (mul_ne_zero (C_ne_zero.mpr he0) hf0) hfe'.symm
  have hf'deg : f'.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective hDK f', hfe', natDegree_C_mul he0]
  have hf'y0 : aeval (a * c) f' = 0 := by
    apply hRE
    rw [map_zero, ← aeval_algebraMap_apply]
    exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval K _)
  set y := algebraMap D R f'.leadingCoeff * (a * c) with hy_def
  set F := f'.integralNormalization with hF_def
  have hFy : aeval y F = 0 := integralNormalization_aeval_eq_zero hf'y0
    (fun x hx => FaithfulSMul.algebraMap_injective D R (by rw [hx, map_zero]))
  have hFm : F.Monic := monic_integralNormalization hf'0
  have hytop : IntermediateField.adjoin K {algebraMap R E y} = ⊤ := by
    rw [hy_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact exists_pow_mul_mem₂ _ _ (leadingCoeff_ne_zero.mpr hf'0) hadjoinEqTop
  have hfin : F.natDegree = (minpoly K (algebraMap R E y)).natDegree := by
    rw [hF_def, natDegree_integralNormalization, hf'deg, hf_def, hdeg _ hadjoinEqTop, hdeg _ hytop]
  have hdvd : ∀ p : D[X], aeval y p = 0 → F ∣ p := by
    intro p hp
    rw [← modByMonic_eq_zero_iff_dvd hFm]
    by_contra hne
    have hr : aeval y (p %ₘ F) = 0 := by
      rw [modByMonic_eq_sub_mul_div p F, map_sub, map_mul, hp, hFy, zero_mul, sub_zero]
    have hrE : aeval (algebraMap R E y) ((p %ₘ F).map (algebraMap D K)) = 0 := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, hr, map_zero]
    have hmap0 : (p %ₘ F).map (algebraMap D K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hDK).mpr hne
    have h1 := minpoly.degree_le_of_ne_zero K _ hmap0 hrE
    rw [degree_map_eq_of_injective hDK] at h1
    have h2 := degree_modByMonic_lt p hFm
    rw [degree_eq_natDegree hFm.ne_zero, hfin,
      ← degree_eq_natDegree (minpoly.ne_zero (hint y))] at h2
    exact lt_irrefl _ (h1.trans_lt h2)
  have hgen : ∀ r : R, ∃ b : D, b ≠ 0 ∧ algebraMap D R b * r ∈ Algebra.adjoin D {y} := by
    intro r
    have hmem : algebraMap R E r ∈
        (IntermediateField.adjoin K {algebraMap R E y}).toSubalgebra := by
      rw [hytop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hint y).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) q
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors D) q, hRE ?_⟩
    change algebraMap R E (aeval y _) = _
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, hbq, Algebra.smul_def,
      Polynomial.algebraMap_apply, map_mul, aeval_C]
    rw [show aeval (algebraMap R E y) q = algebraMap R E r from hq, map_mul,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  choose bb hbb0 hbb using hgen
  refine ⟨F, y, ∏ r ∈ s, bb r, hFm, Finset.prod_ne_zero_iff.mpr fun r _ => hbb0 r, hFy, hdvd,
    fun r => ?_⟩
  have hr : r ∈ Algebra.adjoin D (s : Set R) := hs ▸ Algebra.mem_top
  have hgm : ∀ m : ℕ, algebraMap D R (∏ r ∈ s, bb r) ^ m ∈ Algebra.adjoin D {y} :=
    fun m => pow_mem (Subalgebra.algebraMap_mem _ _) m
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase s bb hx, map_mul, mul_comm (algebraMap D R (bb x)),
      mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hbb x)
  | algebraMap d => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hz
    refine ⟨m1 + m2, ?_⟩
    rw [show algebraMap D R (∏ r ∈ s, bb r) ^ (m1 + m2) * (x + z) =
      algebraMap D R (∏ r ∈ s, bb r) ^ m2 * (algebraMap D R (∏ r ∈ s, bb r) ^ m1 * x) +
        algebraMap D R (∏ r ∈ s, bb r) ^ m1 * (algebraMap D R (∏ r ∈ s, bb r) ^ m2 * z) by
        ring]
    exact add_mem (mul_mem (hgm m2) h1) (mul_mem (hgm m1) h2)
  | mul x z _ _ hx hz =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hz
    refine ⟨m1 + m2, ?_⟩
    rw [show algebraMap D R (∏ r ∈ s, bb r) ^ (m1 + m2) * (x * z) =
      (algebraMap D R (∏ r ∈ s, bb r) ^ m1 * x) * (algebraMap D R (∏ r ∈ s, bb r) ^ m2 * z) by
        ring]
    exact mul_mem h1 h2

theorem exists_adjoinRoot_birational (A R : Type*) [CommRing A] [CharZero A] [CommRing R]
    [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Algebra.FiniteType A R] :
    ∃ (n : ℕ) (F : Polynomial (MvPolynomial (Fin n) A)) (ψ : AdjoinRoot F →ₐ[A] R)
      (g : MvPolynomial (Fin n) A), F.Monic ∧ g ≠ 0 ∧ Function.Injective ψ ∧
        ∀ r : R, ∃ m : ℕ, ψ (AdjoinRoot.of F g) ^ m * r ∈ ψ.range := by
  classical
  have hA := FaithfulSMul.algebraMap_injective A R
  have : IsDomain A := hA.isDomain (algebraMap A R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := R)
  have : Algebra.IsAlgebraic (Algebra.adjoin A (s : Set R)) R := ⟨fun r => by
    have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin A (s : Set R))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := A) (s : Set R)
  have : Finite t := (s.finite_toSet.subset hts).to_subtype
  let e : Fin (Nat.card t) ≃ t := (Finite.equivFin t).symm
  let x : Fin (Nat.card t) → R := Subtype.val ∘ e
  have hx : AlgebraicIndependent A x := ht.1.comp e e.injective
  have hrange : Set.range x = Set.range ((↑) : t → R) := e.surjective.range_comp _
  let : Algebra (MvPolynomial (Fin (Nat.card t)) A) R :=
    (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin (Nat.card t)) A) R :=
    .of_algebraMap_eq fun a => (MvPolynomial.aeval_C x a).symm
  have : FaithfulSMul (MvPolynomial (Fin (Nat.card t)) A) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hx
  have : Algebra.FiniteType (MvPolynomial (Fin (Nat.card t)) A) R :=
    .of_restrictScalars_finiteType A _ R
  have : CharZero (MvPolynomial (Fin (Nat.card t)) A) :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin (Nat.card t)) A) R := by
    have halg := ht.isAlgebraic
    rw [← hrange] at halg
    let : Algebra (Algebra.adjoin A (Set.range x)) (MvPolynomial (Fin (Nat.card t)) A) :=
      hx.aevalEquiv.symm.toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin A (Set.range x)) (MvPolynomial (Fin (Nat.card t)) A)
        R := .of_algebraMap_eq fun z => by
      conv_lhs => rw [← hx.aevalEquiv.apply_symm_apply z]
      exact hx.algebraMap_aevalEquiv _
    exact .extendScalars hx.aevalEquiv.symm.injective
  obtain ⟨F, y, g, hFm, hg, hFy, hdvd, hgen⟩ :=
    exists_monic_primitive (MvPolynomial (Fin (Nat.card t)) A) R
  refine ⟨Nat.card t, F, AdjoinRoot.liftAlgHom F (IsScalarTower.toAlgHom A _ R) y hFy, g, hFm, hg, ?_,
    fun r => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      exact AdjoinRoot.mk_eq_zero.mpr (hdvd p hz)
  · obtain ⟨m, hm⟩ := hgen r
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨p, hp⟩ := hm
    refine ⟨m, AdjoinRoot.mk F p, ?_⟩
    erw [AdjoinRoot.liftAlgHom_mk, AdjoinRoot.liftAlgHom_of]
    exact hp

end SmoothFamily
