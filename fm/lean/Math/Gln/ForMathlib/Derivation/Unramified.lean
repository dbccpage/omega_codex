import Gln.ForMathlib.Derivation.Basic
later_mathlib

noncomputable section

namespace Algebra

section Lift

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [AddCommGroup M] [Module R M] [Module T M]
  [IsScalarTower R T M]

omit [Algebra R S] [IsScalarTower R S T] [IsScalarTower R T M] in
variable (S) in
theorem FormallyUnramified.derivation_eq_zero [FormallyUnramified S T] {D : Derivation R T M}
    (hD : ∀ s, D (algebraMap S T s) = 0) : D = 0 := by
  let : Module S M := .compHom M (algebraMap S T)
  have : IsScalarTower S T M := .of_compHom S T M
  ext t
  simpa [Subsingleton.eq_zero (KaehlerDifferential.D S T t)] using
    ((D.extendScalars S hD).liftKaehlerDifferential_comp_D t).symm

omit [IsScalarTower R T M] in
theorem _root_.Derivation.apply_ringHom_eq_zero_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℤ K] (δ : Derivation R T M) (f : K →+* T) (a : K) : δ (f a) = 0 := by
  obtain ⟨P, root, simple⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_aeval_derivative_ne_zero
  have value (Q : Polynomial ℤ) : Q.aeval (f a) = f (Q.aeval a) :=
    Polynomial.aeval_algHom_apply f.toIntAlgHom a Q
  simpa [value, root, (simple.isUnit.map f).smul_eq_zero] using
    ((δ.restrictScalars ℤ).map_aeval P (f a)).symm

theorem FormallyUnramified.of_derivation_eq_zero (zero : KaehlerDifferential.D R T = 0) :
    FormallyUnramified R T := by
  refine ⟨(Submodule.subsingleton_iff T).1 (subsingleton_of_bot_eq_top ?_)⟩
  rw [← KaehlerDifferential.span_range_derivation, zero, eq_comm, Submodule.span_eq_bot]
  simp

variable (T) in
theorem FormallySmooth.exists_derivation_extension [FormallySmooth S T] [Module S M]
    [IsScalarTower S T M] [IsScalarTower R S M] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  have injective : Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
    rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_δ_mapBaseChange R S T).linearMap_ker_eq,
      LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have surjective := KaehlerDifferential.map_surjective R S T
  obtain ⟨r, retraction⟩ : ∃ r, r ∘ₗ KaehlerDifferential.mapBaseChange R S T = .id :=
    (((KaehlerDifferential.exact_mapBaseChange_map R S T).split_tfae injective surjective).out
      1 2).1 (Module.projective_lifting_property _ .id surjective)
  refine ⟨(D.liftKaehlerDifferential.liftBaseChange T ∘ₗ r).compDer (KaehlerDifferential.D R T),
    fun s ↦ ?_⟩
  have r_apply : r (KaehlerDifferential.D R T (algebraMap S T s)) =
      1 ⊗ₜ KaehlerDifferential.D R S s := by
    simpa using congr($retraction (1 ⊗ₜ KaehlerDifferential.D R S s))
  simp [r_apply]

theorem _root_.Derivation.eq_zero_of_formallyUnramified_quotient (D : Derivation R T M)
    (I : Ideal T) [FormallyUnramified R (T ⧸ I)] (hD : ∀ t ∈ I, D t = 0) : D = 0 := by
  let N := Submodule.torsionBySet T M I
  have mem (t : T) : D t ∈ N := (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨i, hi⟩ ↦ by
    simpa [hD i hi] using hD _ (I.mul_mem_right t hi)
  let ℓ := D.toLinearMap.codRestrict (N.restrictScalars R) mem
  let D' : Derivation R (T ⧸ I) N :=
    .mk' ((I.restrictScalars R).liftQ ℓ fun t ht ↦ Subtype.ext (hD t ht)) <| by
      rintro ⟨t⟩ ⟨t'⟩
      exact Subtype.ext (D.leibniz t t')
  have D'_eq : D' = 0 := FormallyUnramified.derivation_eq_zero R D'.map_algebraMap
  ext t
  exact congr(($D'_eq (Ideal.Quotient.mk I t)).1)

theorem FormallyEtale.of_bijective_mapBaseChange [FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) : FormallyEtale S T := by
  constructor <;> refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  · obtain ⟨ω, rfl⟩ := KaehlerDifferential.map_surjective R S T x
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T ω).2 (h.2 ω)
  · have δ_eq_zero : H1Cotangent.δ R S T x = 0 :=
      h.1 (by rw [(H1Cotangent.exact_δ_mapBaseChange R S T).apply_apply_eq_zero, map_zero])
    obtain ⟨z, rfl⟩ := (H1Cotangent.exact_map_δ R S T x).1 δ_eq_zero
    rw [Subsingleton.elim z 0, map_zero]

theorem _root_.Submodule.exists_smul_mem_of_linearMap_eq_zero {N K : Type*} [AddCommGroup N]
    [Module S N] [Module.Finite S N] [Field K] [Algebra S K] (N' : Submodule S N)
    (h : ∀ f : N →ₗ[S] K, N' ≤ f.ker → f = 0) : ∃ s, algebraMap S K s ≠ 0 ∧ ∀ x, s • x ∈ N' := by
  let p : PrimeSpectrum S := ⟨RingHom.ker (algebraMap S K), RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let κ := p.asIdeal.ResidueField
  let e : κ →ₐ[S] K := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId S K) le_rfl
    fun s hs ↦ isUnit_iff_ne_zero.mpr hs
  have form_eq_zero (ℓ : Module.Dual κ (TensorProduct S κ (N ⧸ N'))) : ℓ = 0 := by
    let f : N →ₗ[S] K :=
      e.toLinearMap ∘ₗ ℓ.restrictScalars S ∘ₗ TensorProduct.mk S κ _ 1 ∘ₗ N'.mkQ
    have f_eq_zero : f = 0 := h f fun x hx ↦ by
      simp [f, (Submodule.Quotient.mk_eq_zero N').2 hx]
    ext x
    simpa [f] using congr($f_eq_zero x)
  have not_mem : p ∉ Module.support S (N ⧸ N') := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton, ← Module.subsingleton_dual_iff κ]
    exact subsingleton_of_forall_eq 0 form_eq_zero
  obtain ⟨s, kills, ne_zero⟩ : ∃ s ∈ Module.annihilator S (N ⧸ N'), s ∉ p.asIdeal := by
    rwa [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at not_mem
  exact ⟨s, ne_zero, fun x ↦
    (Submodule.Quotient.mk_eq_zero N').1 (Module.mem_annihilator.1 kills (N'.mkQ x))⟩

end Lift

section Point

variable {R S T Z : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing Z] [Algebra R S]
  [Algebra R Z] [Algebra S Z]

theorem _root_.Derivation.eq_zero_of_formallyUnramified_span [IsScalarTower R S Z]
    (D : Derivation R S Z) {s : Set S} [FormallyUnramified R (S ⧸ Ideal.span s)]
    (point : ∀ f ∈ s, algebraMap S Z f = 0) (tangent : ∀ f ∈ s, D f = 0) : D = 0 :=
  D.eq_zero_of_formallyUnramified_quotient (Ideal.span s) fun _ ↦
    D.apply_mem_of_mem_span (J := ⊥) point tangent

theorem _root_.Derivation.exists_descend {M : Type*} [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [AddCommGroup M] [Module R M] [Module S M] [Module T M]
    [IsScalarTower S T M] (D : Derivation R S M) (surjective : Function.Surjective (algebraMap S T))
    {s : Set S} (ker_eq : RingHom.ker (algebraMap S T) = Ideal.span s) (kills : ∀ f ∈ s, D f = 0) :
    ∃ D' : Derivation R T M, ∀ f, D' (algebraMap S T f) = D f := by
  have zero (f) (hf : f ∈ Ideal.span s) : D f = 0 := by
    induction hf using Submodule.span_induction with
    | smul a f hf => simp [*, ← algebraMap_smul T f, RingHom.mem_ker.1 (ker_eq.ge hf)]
    | _ => simp [*]
  let ℓ := LinearMap.liftOfSurjective (f := (IsScalarTower.toAlgHom R S T).toLinearMap) surjective
    ⟨D.toLinearMap, fun f hf ↦ zero f (ker_eq.le hf)⟩
  have value (f : S) : ℓ (algebraMap S T f) = D f := LinearMap.equivOfSurjective_apply ..
  exact ⟨.mk' ℓ (surjective.forall₂.2 (by simp [← map_mul, value])), value⟩

end Point

theorem FormallyUnramified.finite_algHom (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [FormallyUnramified R S] [EssFiniteType R S] :
    Finite (S →ₐ[R] K) := by
  have : Module.Finite K (TensorProduct R K S) :=
    FormallyUnramified.finite_of_free K (TensorProduct R K S)
  exact .of_equiv _ (AlgHom.liftEquiv R K S K).symm

end Algebra
