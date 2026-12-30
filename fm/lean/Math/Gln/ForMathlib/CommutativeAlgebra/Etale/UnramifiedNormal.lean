import Gln.ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
later_mathlib

open IsLocalRing
open scoped TensorProduct

theorem IsLocalRing.isField_of_isIntegrallyClosedIn (O L : Type*) [CommRing O] [IsLocalRing O]
    [CommRing L] [IsSemisimpleRing L] [Algebra O L] [IsIntegrallyClosedIn O L] : IsField L := by
  have : Nontrivial L := (IsIntegralClosure.algebraMap_injective O O L).nontrivial
  refine Ring.isField_iff_isSimpleOrder_ideal.2 ⟨fun I ↦ ?_⟩
  obtain ⟨e, idempotent, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  obtain ⟨e, rfl⟩ : ∃ a, algebraMap O L a = e := IsIntegrallyClosedIn.isIntegral_iff.1
    ⟨.X * (.X - 1), by monicity!, by simp [mul_sub, idempotent.eq]⟩
  obtain unit | unit := isUnit_or_isUnit_one_sub_self e
  · exact .inr (Ideal.span_singleton_eq_top.2 (unit.map _))
  · exact .inl (Ideal.span_singleton_eq_bot.2 <|
      (unit.map (algebraMap O L)).mul_left_eq_zero.1 (by simp [mul_sub, idempotent.eq]))

theorem Algebra.Etale.isDomain_and_isIntegrallyClosed (R : Type*) {A : Type*} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Etale R A] (q : Ideal A)
    [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let O := Localization.AtPrime q
  let F := FractionRing R
  have reduced := FormallyUnramified.isReduced_of_field F (F ⊗[R] O)
  have finite := FormallyUnramified.finite_of_free F (F ⊗[R] O)
  have artinian := IsArtinianRing.of_finite F (F ⊗[R] O)
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (F ⊗[R] O)
  have : IsSemisimpleRing (O ⊗[R] F) := (TensorProduct.comm R F O).toRingEquiv.isSemisimpleRing
  have commutes : Function.Bijective (TensorProduct.toIntegralClosure R O F) :=
    TensorProduct.toIntegralClosure_bijective_of_tower (S := A)
      TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization q.primeCompl)
  have onto : Function.Surjective (algebraMap R (integralClosure R F)) := fun y ↦
    (IsIntegrallyClosed.isIntegral_iff.1 y.2).imp fun _ ↦ Subtype.ext
  have injective : Function.Injective (algebraMap O (O ⊗[R] F)) :=
    TensorProduct.includeLeft_injective (S := R) (IsFractionRing.injective R F)
  have : IsIntegrallyClosedIn O (O ⊗[R] F) := isIntegrallyClosedIn_iff.2 ⟨injective, fun {a} ha ↦
    (commutes.2.comp (TensorProduct.includeLeft_surjective R O onto) ⟨a, ha⟩).imp
      fun _ ↦ congrArg Subtype.val⟩
  let := (isField_of_isIntegrallyClosedIn O (O ⊗[R] F)).toField
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 injective
  exact ⟨injective.isDomain, .of_isIntegrallyClosedIn O (O ⊗[R] F)⟩

theorem Algebra.FormallyUnramified.algHom_ext_of_isLocalRing {R S A k : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing A] [IsLocalRing A] [EssFiniteType R S]
    [FormallyUnramified R S] [Algebra R A] [CommRing k] [Nontrivial k] [Algebra R k]
    (ρ : A →ₐ[R] k) {f g : S →ₐ[R] A} (h : ρ.comp f = ρ.comp g) : f = g := by
  have residue_eq : ρ (TensorProduct.productMap f g (elem R S)) = 1 := by
    have : ρ.comp (TensorProduct.productMap f g) = (ρ.comp g).comp (TensorProduct.lmul' R) := by
      ext x
      · simpa using congr($h x)
      · simp
    simpa [lmul_elem] using congr($this (elem R S))
  have key (x : S) : g x * TensorProduct.productMap f g (elem R S) =
      f x * TensorProduct.productMap f g (elem R S) := by
    simpa using congr(TensorProduct.productMap f g $(one_tmul_mul_elem (R := R) x))
  obtain unit | unit := isUnit_or_isUnit_one_sub_self (TensorProduct.productMap f g (elem R S))
  · exact AlgHom.ext fun x ↦ (unit.mul_right_cancel (key x)).symm
  · simpa [residue_eq] using unit.map ρ

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

theorem Subalgebra.isLocalization_atPrime_of_le [IsLocalRing O] [Algebra.EssFiniteType R O]
    (A : Subalgebra R O) (le : Algebra.EssFiniteType.subalgebra R O ≤ A) :
    IsLocalization.AtPrime O ((maximalIdeal O).under A) := by
  refine (isLocalization_iff _ _).2 ⟨fun b ↦ notMem_maximalIdeal.1 b.2, fun x ↦ ?_,
    fun h ↦ ⟨1, by rw [Subtype.val_injective h]⟩⟩
  obtain ⟨⟨a, b, unit⟩, eq⟩ := IsLocalization.surj (Algebra.EssFiniteType.submonoid R O) x
  exact ⟨(inclusion le a, ⟨inclusion le b, notMem_maximalIdeal.2 unit⟩), eq⟩

namespace Algebra

open Polynomial

variable (R O) in
theorem FormallyUnramified.exists_standardEtalePair [IsLocalRing O] [EssFiniteType R O]
    [FormallyUnramified R O] : ∃ (P : StandardEtalePair R) (y : O), P.HasMap y ∧
      ∀ x : O, ∃ a b : R[X], IsUnit (aeval y b) ∧ x * aeval y b = aeval y a := by
  let A := EssFiniteType.subalgebra R O
  let q := (maximalIdeal O).under A
  have := A.isLocalization_atPrime_of_le le_rfl
  have : IsUnramifiedAt R q :=
    .of_equiv ((IsLocalization.algEquiv q.primeCompl O (Localization.AtPrime q)).restrictScalars R)
  obtain ⟨t, ht, E, φ, surjective⟩ := IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) q
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R E.Ring) := inferInstance
  let ψ : Localization.Away t →ₐ[R] O :=
    IsLocalization.Away.liftAlgHom (f := A.val) t (notMem_maximalIdeal.1 ht)
  let χ := ψ.comp φ
  let y := χ P.x
  have root : P.HasMap y := P.hasMap.map χ
  have polynomial (c : A) : ∃ (a : R[X]) (n : ℕ), c * aeval y P.g ^ n = aeval y a := by
    obtain ⟨z, image⟩ : ∃ z, χ z = c :=
      (surjective (algebraMap A _ c)).imp fun z eq ↦ by simp [χ, eq, ψ]
    obtain ⟨a, n, eq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x z
    exact ⟨a, n, by simpa [y, aeval_algHom_apply, image] using congrArg χ eq⟩
  refine ⟨P.P, y, root, fun x ↦ ?_⟩
  obtain ⟨⟨c, d, hd⟩, eq : x * d = c⟩ := IsLocalization.surj q.primeCompl x
  have unit : IsUnit (d : O) := notMem_maximalIdeal.1 hd
  obtain ⟨a, m, ha⟩ := polynomial c
  obtain ⟨b, n, hb⟩ := polynomial d
  refine ⟨a * P.g ^ n, b * P.g ^ m, by simp [← hb, unit, root.2.pow], ?_⟩
  simp only [map_mul, map_pow, ← ha, ← hb, ← eq]
  ring

variable (R O) [IsDomain R] [IsIntegrallyClosed R] [FaithfulSMul R O] [EssFiniteType R O]
  [FormallyUnramified R O]

theorem FormallyUnramified.isDomain_and_formallyEtale_and_isIntegrallyClosed [IsLocalRing O] :
    IsDomain O ∧ FormallyEtale R O ∧ IsIntegrallyClosed O := by
  obtain ⟨P, y, hy, fraction⟩ := FormallyUnramified.exists_standardEtalePair R O
  let φ := P.lift y hy
  let q := (maximalIdeal O).comap φ
  let S := Localization.AtPrime q
  let ψ : S →ₐ[R] O :=
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := φ) fun a ↦ notMem_maximalIdeal.1 a.2
  have value (a : R[X]) : φ (aeval P.X a) = aeval y a := by rw [← aeval_algHom_apply, P.lift_X]
  have surjective : Function.Surjective ψ := (IsLocalization.lift_surjective_iff _).2 fun x ↦
    have ⟨a, b, unit, eq⟩ := fraction x
    ⟨(aeval P.X a, ⟨aeval P.X b, by simpa [q, value]⟩), by simpa [value]⟩
  obtain ⟨domain, normal⟩ := Etale.isDomain_and_isIntegrallyClosed R q
  have algebraic := isAlgebraic_of_formallyUnramified R S
  have injective : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun x zero ↦ by
    by_contra ne
    exact Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker ψ) ne zero (algebraic.1 x)
      (by ext; simp)
  let e := AlgEquiv.ofBijective ψ ⟨injective, surjective⟩
  exact ⟨e.symm.injective.isDomain, .of_equiv e, .of_equiv e.toRingEquiv⟩

theorem FormallyUnramified.formallyEtale_and_isIntegrallyClosed [IsDomain O] :
    FormallyEtale R O ∧ IsIntegrallyClosed O := by
  have (q : Ideal O) [q.IsPrime] : FaithfulSMul R (Localization.AtPrime q) := .trans R O _
  have localRing (q : Ideal O) [q.IsPrime] :=
    (isDomain_and_formallyEtale_and_isIntegrallyClosed R (Localization.AtPrime q)).2
  exact ⟨etaleLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun q ↦ (localRing q.asIdeal).1),
    .of_localization_maximal fun q _ _ ↦ (localRing q).2⟩

end Algebra
