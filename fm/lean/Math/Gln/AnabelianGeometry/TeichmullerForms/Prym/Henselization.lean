import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym

namespace Henselization
open TensorProduct nonZeroDivisors

variable (A S : Type) [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]

theorem isSemisimpleRing_genericFibre [Algebra.Etale A S] : IsSemisimpleRing (S ⊗[A] FractionRing A) := by
  have := Algebra.FormallyUnramified.finite_of_free (FractionRing A) (FractionRing A ⊗[A] S)
  have := Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) (FractionRing A ⊗[A] S)
  have := IsArtinianRing.of_finite (FractionRing A) (FractionRing A ⊗[A] S)
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (FractionRing A ⊗[A] S)
  exact (Algebra.TensorProduct.comm A (FractionRing A) S).toRingEquiv.isSemisimpleRing

theorem injective_of_flat [Nontrivial S] [Module.Flat A S] : Function.Injective (algebraMap A S) :=
  FaithfulSMul.algebraMap_injective A S

variable [IsIntegrallyClosed A]

omit [IsDomain A] in
theorem isIntegrallyClosedIn_genericFibre [Algebra.Smooth A S] : IsIntegrallyClosedIn S (S ⊗[A] FractionRing A) := by
  refine isIntegrallyClosedIn_iff.2
    ⟨Algebra.TensorProduct.includeLeft_injective (S := A) (IsFractionRing.injective A _), fun {x} hx => ?_⟩
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := A) (S := S) (B := FractionRing A)).2 ⟨x, hx⟩
  obtain rfl : (toIntegralClosure A S (FractionRing A) y).1 = x := congrArg Subtype.val hy
  clear hy hx
  induction y with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, Subalgebra.coe_add]⟩
  | tmul s a =>
    obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).1 a.2
    refine ⟨b • s, show (b • s) ⊗ₜ 1 = s ⊗ₜ a.1 from ?_⟩
    rw [smul_tmul, ← hb, Algebra.algebraMap_eq_smul_one]

theorem isIntegrallyClosed_of_etale [IsDomain S] [Algebra.Etale A S] : IsIntegrallyClosed S := by
  have h := isIntegrallyClosedIn_genericFibre A S
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 (isIntegrallyClosedIn_iff.1 h).1
  have := isSemisimpleRing_genericFibre A S
  have : IsDomain (S ⊗[A] FractionRing A) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid S A⁰) _
      (map_le_nonZeroDivisors_of_injective _ (injective_of_flat A S) le_rfl)
  let := (IsArtinianRing.isField_of_isDomain (S ⊗[A] FractionRing A)).toField
  exact .of_isIntegrallyClosedIn S (S ⊗[A] FractionRing A)

variable {S} in
theorem exists_mul_eq_self [Algebra.Etale A S] (x : S) :
    ∃ e : S, x * e = x ∧ ∃ a ∈ A⁰, x ∣ e * algebraMap A S a := by
  obtain ⟨T, _, _, _, _, hi, h⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra S T), IsSemisimpleRing T ∧
      IsLocalization (Algebra.algebraMapSubmonoid S A⁰) T ∧ Function.Injective (algebraMap S T) ∧
      ∀ {x : T}, IsIntegral S x → ∃ y, algebraMap S T y = x :=
    ⟨S ⊗[A] FractionRing A, inferInstance, inferInstance, isSemisimpleRing_genericFibre A S, inferInstance,
      isIntegrallyClosedIn_iff.1 (isIntegrallyClosedIn_genericFibre A S)⟩
  obtain ⟨e, he, hx⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {algebraMap S T x})
  have hint : IsIntegral S e := by
    refine ⟨_, (Polynomial.monic_X (R := S)).mul (Polynomial.monic_X_sub_C (1 : S)), ?_⟩
    simp [mul_sub, he.eq]
  obtain ⟨e, rfl⟩ := h hint
  obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.1 hx.le
  obtain ⟨v, hv⟩ := Ideal.span_singleton_le_span_singleton.1 hx.ge
  obtain ⟨⟨y, b⟩, hy⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S A⁰) v
  obtain ⟨a, ha, hb⟩ := b.2
  refine ⟨e, hi ?_, a, ha, y, hi ?_⟩
  · rw [map_mul, hu, mul_right_comm, he.eq]
  · rw [map_mul, map_mul, hv, mul_assoc, hb, hy]

variable {S} in
theorem isEtaleAt_of_isUnramifiedAt [IsDomain S] [FaithfulSMul A S] [Algebra.FiniteType A S] (Q : Ideal S) [Q.IsPrime]
    [Algebra.IsUnramifiedAt A Q] : Algebra.IsEtaleAt A Q := by
  obtain ⟨f, hf, P, φ, hφ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := A) Q
  suffices Algebra.FormallyEtale A (Localization.Away f) from
    Algebra.basicOpen_subset_etaleLocus_iff.2 this (show ⟨Q, ‹_›⟩ ∈ PrimeSpectrum.basicOpen f from hf)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors (ne_of_mem_of_not_mem Q.zero_mem hf).symm
  have := IsLocalization.isDomain_localization hle
  have hi : Function.Injective (algebraMap A (Localization.Away f)) :=
    (IsLocalization.injective (Localization.Away f) hle).comp (FaithfulSMul.algebraMap_injective A S)
  algebraize [φ.toRingHom]
  suffices Algebra.FormallyEtale P.Ring (Localization.Away f) from .comp A P.Ring _
  refine (Algebra.FormallyEtale.iff_of_surjective hφ).2 (le_antisymm Ideal.mul_le_left fun x hx => ?_)
  obtain ⟨e, he, a, ha, hd⟩ := exists_mul_eq_self A x
  have : φ (e * algebraMap A _ a) = 0 := Ideal.mem_of_dvd _ hd hx
  rw [map_mul, φ.commutes] at this
  exact he ▸ Ideal.mul_mem_mul hx ((mul_eq_zero.1 this).resolve_right (map_ne_zero_of_mem_nonZeroDivisors _ hi ha))

end Henselization

theorem etale_of_formallyUnramified (A R : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    [Algebra.FiniteType A R] [Algebra.FormallyUnramified A R] : Algebra.Etale A R :=
  ⟨Algebra.etaleLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun Q => Henselization.isEtaleAt_of_isUnramifiedAt A Q.1),
    Algebra.FinitePresentation.of_finiteType.1 ‹_›⟩

theorem isIntegrallyClosed_of_smooth (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.Smooth k A] : IsIntegrallyClosed A := by
  refine .of_localization_maximal fun p _ _ => ?_
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have hle : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.2 hf
  have h₀ := hle.trans p.primeCompl_le_nonZeroDivisors
  have := IsLocalization.isDomain_localization h₀
  have := Henselization.isIntegrallyClosed_of_etale (MvPolynomial (Fin n) k) (Localization.Away f)
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away f) (Localization.AtPrime p) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away f) (Localization.AtPrime p) _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f) (Localization.AtPrime p) _ _ hle
  exact isIntegrallyClosed_of_isLocalization _ (p.primeCompl.map (algebraMap A (Localization.Away f)))
    (map_le_nonZeroDivisors_of_injective _ (IsLocalization.injective _ h₀) p.primeCompl_le_nonZeroDivisors)

def henselization (A : Type) {K : Type} [CommRing A] [Field K] [Algebra A K] (O : ValuationSubring K) : Set K :=
  {f | ∃ R : Subalgebra A K, Algebra.Etale A R ∧ f ∈ R ∧ ∀ r ∈ R, r ∈ O}

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {O : ValuationSubring K}

theorem mem_of_mem_henselization {f : K} (h : f ∈ henselization A O) : f ∈ O :=
  let ⟨_, _, hf, hO⟩ := h
  hO f hf

theorem div_mem_henselization {R : Subalgebra A K} [Algebra.Etale A R] (hR : ∀ r ∈ R, r ∈ O) {a b : K}
    (ha : a ∈ R) (hb : b ∈ R) (hO : b⁻¹ ∈ O) : a / b ∈ henselization A O := by
  obtain rfl | h₀ := eq_or_ne b 0
  · exact ⟨R, ‹_›, by simp, hR⟩
  lift a to R using ha
  lift b to R using hb
  let φ : Localization.Away b →ₐ[A] K := IsLocalization.Away.liftAlgHom b (f := R.val) h₀.isUnit
  have hφ (r : R) : φ (algebraMap R _ r) = r := IsLocalization.lift_eq (M := .powers b) _ r
  have hi : Function.Injective φ := IsLocalization.injective_of_map_algebraMap_zero (M := .powers b) _ φ.toRingHom
    fun r hr => by rw [show r = 0 from Subtype.ext ((hφ r).symm.trans hr), map_zero]
  refine ⟨φ.range, .of_equiv (AlgEquiv.ofInjective φ hi), φ.mem_range.2
    ⟨IsLocalization.mk' _ a ⟨b, Submonoid.mem_powers b⟩, ?_⟩, fun r hr => ?_⟩
  · rw [eq_div_iff h₀, ← hφ b, ← map_mul, IsLocalization.mk'_spec_mk, hφ]
  · obtain ⟨x, rfl⟩ := φ.mem_range.1 hr
    obtain ⟨n, r, h⟩ := IsLocalization.Away.surj b x
    have : φ x = r * b.1⁻¹ ^ n := by
      rw [← hφ r, ← h, map_mul, map_pow, hφ, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n h₀)]
    exact this ▸ mul_mem (hR r r.2) (pow_mem hO n)

namespace Henselization
open TensorProduct

variable [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [FaithfulSMul A K]

theorem etale_sup (R S : Subalgebra A K) [Algebra.Etale A R] [Algebra.Etale A S] : Algebra.Etale A ↥(R ⊔ S) := by
  have := Algebra.Etale.comp A R (R ⊗[A] S)
  have := Algebra.FormallyUnramified.of_surjective _ (R.mulMap'_surjective S)
  have := Algebra.FiniteType.of_surjective _ (R.mulMap'_surjective S)
  exact etale_of_formallyUnramified A _

theorem exists_etale (hA : ∀ a, algebraMap A K a ∈ O) {E : Set K} (hE : E.Finite) (h : E ⊆ henselization A O) :
    ∃ R : Subalgebra A K, Algebra.Etale A R ∧ E ⊆ R ∧ ∀ r ∈ R, r ∈ O := by
  let V : Subalgebra A K := { O.toSubring.toSubsemiring with algebraMap_mem' := hA }
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    exact ⟨⊥, .of_equiv (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective A K)).symm,
      Set.empty_subset _, fun _ hr => bot_le (a := V) hr⟩
  | insert _ _ ih =>
    obtain ⟨⟨R, _, hf, hR⟩, h⟩ := Set.insert_subset_iff.1 h
    obtain ⟨S, _, hE, hS⟩ := ih h
    exact ⟨R ⊔ S, etale_sup R S, Set.insert_subset (Algebra.mem_sup_left hf) fun _ h => Algebra.mem_sup_right (hE h),
      fun _ hr => sup_le (c := V) hR hS hr⟩

theorem div_mem {a b : K} (ha : a ∈ henselization A O) (hb : b ∈ henselization A O) (hO : b⁻¹ ∈ O) :
    a / b ∈ henselization A O := by
  have ⟨S, _, _, hS⟩ := ha
  obtain ⟨R, _, h, hR⟩ := exists_etale (fun a => hS _ (S.algebraMap_mem a)) (Set.toFinite _) (Set.pair_subset ha hb)
  exact div_mem_henselization hR (h (.inl rfl)) (h (.inr rfl)) hO

end Henselization
end MainClauses.AnabelianReciprocity.Forms.Prym
