import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Integral
open Polynomial

section subalgebras
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {A B : Subalgebra k F} {f : F}

theorem of_le (hf : IsIntegral A f) (h : A ≤ B) : IsIntegral B f :=
  hf.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id F) rfl

theorem of_mem (hf : f ∈ A) : IsIntegral A f := isIntegral_algebraMap (x := (⟨f, hf⟩ : A))

theorem trans (hf : IsIntegral B f) (h : ∀ b ∈ B, IsIntegral A b) : IsIntegral A f :=
  isIntegral_trans (A := integralClosure A F) f (of_le (B := (integralClosure A F).restrictScalars k) hf h)

theorem exists_pow_mul {S : Set F} {g : F} (hS : S ⊆ A) (hg : g ∈ A)
    (hf : IsIntegral (Algebra.adjoin k (insert g⁻¹ S)) f) : ∃ n : ℕ, IsIntegral A (g ^ n * f) := by
  obtain rfl | h₀ := eq_or_ne g 0
  · exact ⟨1, by simpa using isIntegral_zero⟩
  let L := Localization.Away (⟨g, hg⟩ : A)
  let j : L →ₐ[A] F := IsLocalization.Away.liftAlgHom (⟨g, hg⟩ : A) (f := Algebra.ofId A F) h₀.isUnit
  have le : Algebra.adjoin k (insert g⁻¹ S) ≤ j.range.restrictScalars k := by
    refine Algebra.adjoin_le (Set.insert_subset ⟨IsLocalization.Away.invSelf (⟨g, hg⟩ : A), ?_⟩
      fun a ha => j.range.algebraMap_mem ⟨a, hS ha⟩)
    have := congr(j $(IsLocalization.Away.mul_invSelf (S := L) (⟨g, hg⟩ : A)))
    rw [map_mul, map_one, j.commutes] at this
    exact eq_inv_of_mul_eq_one_right this
  obtain ⟨P, hP, e⟩ := hf
  obtain ⟨Q, hQ, -, mo⟩ := lifts_and_natDegree_eq_and_monic (f := j.toRingHom)
    ((lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact le (P.coeff n).2) (hP.map (algebraMap _ F))
  algebraize [j.toRingHom]
  have : IsIntegral L f := ⟨Q, mo, by rw [← eval_map] at e ⊢; exact hQ.symm ▸ e⟩
  obtain ⟨⟨_, n, rfl⟩, h⟩ := this.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨g, hg⟩ : A))
  exact ⟨n, h⟩

theorem coeff_minpoly {K : IntermediateField k F} (h : A ≤ K.toSubalgebra) (hf : IsIntegral A f) (i : ℕ) :
    IsIntegral A ((minpoly K f).coeff i : F) := by
  have hK : IsIntegral K f := of_le hf h
  obtain ⟨P, hP, e⟩ := hf
  let j : A →+* K := (Subalgebra.inclusion h).toRingHom
  have dvd := Polynomial.map_dvd (algebraMap K F)
    (minpoly.dvd K f (p := P.map j) (by rw [aeval_def, eval₂_map]; exact e))
  rw [Polynomial.map_map] at dvd
  simpa using isIntegral_coeff_of_dvd P _ hP ((minpoly.monic hK).map _) dvd i

end subalgebras

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem finite_of_isAlgebraic (k E L : Type*) [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [IsScalarTower k E L] [Algebra.IsAlgebraic k E] [Algebra.EssFiniteType k L] :
    Module.Finite k E := by
  obtain ⟨s, hy⟩ := exists_isTranscendenceBasis k L
  generalize (Subtype.val : s → L) = y at hy
  let k' := IntermediateField.adjoin k (Set.range y)
  have := hy.isAlgebraic_field
  have : Algebra.EssFiniteType k' L := .of_comp k k' L
  have : Module.Finite k' L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis k E
  suffices h : LinearIndependent k' fun i => algebraMap E L (b i) from
    have := h.finite; .of_basis b
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k (Set.range y)), linearIndependent_iff']
  intro I g hg i hi
  have ex (i) : ∃ P, MvPolynomial.aeval (R := k) y P = (g i).1 :=
    (Algebra.adjoin_range_eq_range_aeval k y).le (g i).2
  choose P hP using ex
  have zero : ∑ i ∈ I, b i • (P i).map (algebraMap k E) = 0 := by
    refine (hy.1.extendScalars E).eq_zero_of_aeval_eq_zero _ ?_
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, MvPolynomial.aeval_map_algebraMap, hP, Algebra.smul_def, mul_comm]
    rfl
  have : P i = 0 := by
    ext m
    refine linearIndependent_iff'.1 b.linearIndependent I (fun i => (P i).coeff m) ?_ i hi
    have := congr(($zero).coeff m)
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_map] at this
    simpa [Algebra.smul_def, mul_comm] using this
  exact Subtype.ext (by rw [← hP, this, map_zero]; rfl)

theorem finite_of_isIntegrallyClosed (P L : Type*) [CommRing P] [IsDomain P] [CharZero P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [Field L] [Algebra P L] [FaithfulSMul P L] [Algebra.EssFiniteType P L] :
    Module.Finite P (integralClosure P L) := by
  let _ := FractionRing.liftAlgebra P L
  let E := algebraicClosure (FractionRing P) L
  have : Algebra.EssFiniteType (FractionRing P) L := .of_comp P _ L
  have := finite_of_isAlgebraic (FractionRing P) E L
  have := IsIntegralClosure.finite P (FractionRing P) E (integralClosure P E)
  refine .of_surjective (E.val.restrictScalars P).mapIntegralClosure.toLinearMap fun x => ?_
  exact ⟨⟨⟨x, mem_algebraicClosure_iff'.2 (IsIntegral.tower_top x.2)⟩,
    (isIntegral_algHom_iff (E.val.restrictScalars P) Subtype.val_injective).1 x.2⟩, rfl⟩

theorem finite (k A R : Type*) [Field k] [CharZero k] [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R] [Algebra A R] [IsScalarTower k A R] [FaithfulSMul A R]
    [Algebra.FiniteType k A] [Algebra.EssFiniteType k R] : Module.Finite A (integralClosure A R) := by
  obtain ⟨n, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let _ : Algebra P A := g.toRingHom.toAlgebra
  let _ : Algebra P R := ((algebraMap A R).comp g.toRingHom).toAlgebra
  have : IsScalarTower P A R := .of_algebraMap_eq' rfl
  have : IsScalarTower k P R := .of_algebraMap_eq fun c => (((IsScalarTower.toAlgHom k A R).comp g).commutes c).symm
  have : Algebra.IsIntegral P A := ⟨int⟩
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((FaithfulSMul.algebraMap_injective A R).comp inj)
  have : Algebra.EssFiniteType P R := .of_comp k P R
  have := finite_of_isIntegrallyClosed P (FractionRing R)
  let j : integralClosure A R →ₐ[P] integralClosure P (FractionRing R) :=
    ((IsScalarTower.toAlgHom P R (FractionRing R)).comp ((integralClosure A R).val.restrictScalars P)).codRestrict _
      fun x => (isIntegral_trans (A := A) x.1 x.2).algebraMap
  have := Module.Finite.of_injective j.toLinearMap fun x y h =>
    Subtype.ext (IsFractionRing.injective R (FractionRing R) congr($h.1))
  exact .of_restrictScalars_finite P A _

theorem fg {k S : Type*} [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S] {A R : Subalgebra k S}
    [Algebra.EssFiniteType k R] (hA : A.FG) (h : A ≤ R) : (R ⊓ (integralClosure A S).restrictScalars k).FG := by
  let _ : Algebra A R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k A R := .of_algebraMap_eq' rfl
  have : IsScalarTower A R S := .of_algebraMap_eq' rfl
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective h)
  have := A.fg_iff_finiteType.1 hA
  have := finite k A R
  have fin : Algebra.FiniteType k (integralClosure A R) := .trans (S := A) inferInstance inferInstance
  convert (((integralClosure A R).restrictScalars k).fg_iff_finiteType.2 fin).map R.val
  have key (x : R) := isIntegral_algHom_iff (IsScalarTower.toAlgHom A R S) Subtype.val_injective (x := x)
  ext f
  exact ⟨fun hf => ⟨⟨f, hf.1⟩, (key _).1 hf.2, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, (key x).2 hx⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Integral
