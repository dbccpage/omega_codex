import Gln.ForMathlib.CommutativeAlgebra.Complete.Lifting
import Gln.ForMathlib.CommutativeAlgebra.Etale.Coordinates
import Gln.ForMathlib.Derivation.Generators

open IsLocalRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

open MvPolynomial in
theorem RingHom.FormallySmooth.algebraicIndependent [FaithfulSMul R B] {σ : Type*} [Fintype σ]
    {y : σ → B} (smooth : (aeval (R := R) y).toRingHom.FormallySmooth) :
    AlgebraicIndependent R y := by
  obtain ⟨τ, expansion, -⟩ := smooth.exists_taylor_expansion (.id R B) (·)
  let shift := aeval (R := R) fun i ↦ C (y i) + X i
  let series := (coeToMvPowerSeries.algHom (σ := σ) (R := B) B).restrictScalars R
  have taylor : series.comp shift = τ.comp (aeval y) :=
    algHom_ext fun i ↦ by simp [series, shift, expansion, MvPolynomial.coe_add]
  let back := (aeval (R := B) fun i ↦ X i - C (y i)).restrictScalars R
  have inverse : back.comp shift = mapAlgHom (Algebra.ofId R B) :=
    algHom_ext fun i ↦ by simp [back, shift]
  refine algebraicIndependent_iff.2 fun P relation ↦ ?_
  have shifted : shift P = 0 := by simpa [series, relation] using congr($taylor P)
  have zero : map (algebraMap R B) P = 0 := by simpa [shifted] using! congr($inverse P).symm
  exact (map_eq_zero_iff _ (map_injective _ (FaithfulSMul.algebraMap_injective R B))).1 zero

variable [IsLocalRing B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]

open KaehlerDifferential in
theorem Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top [FaithfulSMul R B]
    {κ : Type*} {y : κ → B} (span : Submodule.span B (.range fun l ↦ D R B (y l)) = ⊤) :
    ∃ (n : ℕ) (I : Fin n → κ), AlgebraicIndependent R (y ∘ I) ∧
      Submodule.span B (.range fun i ↦ D R B (y (I i))) = ⊤ := by
  obtain ⟨τ, I, b, hb : ∀ l, b l = D R B (y (I l))⟩ := Module.exists_basis_of_span_of_flat _ span
  have := Module.Finite.finite_basis b
  let e := Finite.equivFin τ
  have eq (i) : b.reindex e i = D R B (y (I (e.symm i))) := by simp [hb]
  exact ⟨_, I ∘ e.symm, (formallyEtale_aeval_of_basis _ eq).formallySmooth.algebraicIndependent,
    funext eq ▸ (b.reindex e).span_eq⟩

variable (R B) in
theorem Algebra.exists_smooth_subalgebra [IsNoetherianRing R] (S : Finset B) :
    ∃ A : Subalgebra R B, Smooth R A ∧ ∀ x ∈ S, x ∈ A := by
  classical
  let A₀ := adjoin R (↑(EssFiniteType.finset R B ∪ S) : Set B)
  let Q := (maximalIdeal B).under A₀
  have : IsLocalization.AtPrime B Q := A₀.isLocalization_atPrime_of_le (adjoin_mono (by simp))
  have : FinitePresentation R A₀ :=
    FinitePresentation.of_finiteType.1 (.adjoin_of_finite (Finset.finite_toSet _))
  have : IsSmoothAt R Q := .of_equiv
    ((IsLocalization.algEquiv Q.primeCompl B (Localization.AtPrime Q)).restrictScalars R)
  obtain ⟨f, hf, smooth⟩ := IsSmoothAt.exists_notMem_smooth R Q
  let φ : Localization.Away f →ₐ[R] B :=
    IsLocalization.Away.liftAlgHom f (f := A₀.val) (notMem_maximalIdeal.1 hf)
  have injective : Function.Injective φ :=
    IsLocalization.injective_of_map_algebraMap_zero (M := .powers f) _ φ.toRingHom
      fun a ha ↦ by simp_all [φ]
  exact ⟨φ.range, .of_equiv (.ofInjective φ injective),
    fun x hx ↦ ⟨algebraMap A₀ _ ⟨x, subset_adjoin (by simp [hx])⟩, by simp [φ]⟩⟩
