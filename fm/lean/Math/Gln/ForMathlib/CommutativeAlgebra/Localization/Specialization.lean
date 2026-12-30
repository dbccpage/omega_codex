import Gln.ForMathlib.Polynomial.Multivariate.Descent

open MvPolynomial

def SpecializesOver (R : Type*) {K L σ : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (x : σ → K) (y : σ → L) : Prop :=
  ∀ q : MvPolynomial σ R, aeval x q = 0 → aeval y q = 0

namespace SpecializesOver

variable {R K L M σ τ : Type*} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M] {x : σ → K} {y : σ → L} {z : σ → M}

theorem refl (x : σ → K) : SpecializesOver R x x := fun _ hq => hq

theorem trans (hxy : SpecializesOver R x y) (hyz : SpecializesOver R y z) :
    SpecializesOver R x z := fun q hq => hyz q (hxy q hq)

theorem comp (hxy : SpecializesOver R x y) (e : τ → σ) : SpecializesOver R (x ∘ e) (y ∘ e) := by
  intro q
  simpa only [aeval_rename] using hxy (rename e q)

theorem aeval (hxy : SpecializesOver R x y) (p : τ → MvPolynomial σ R) :
    SpecializesOver R (fun t => aeval x (p t)) fun t => aeval y (p t) := by
  intro q
  simpa only [aeval_bind₁] using hxy (bind₁ p q)

theorem algHom_comp (x : σ → K) (f : K →ₐ[R] L) : SpecializesOver R x (f ∘ x) := by
  intro q hq
  rw [Function.comp_def, ← comp_aeval_apply, hq, map_zero]

theorem of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    SpecializesOver R (f ∘ x) x := by
  intro q hq
  rwa [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff f hf] at hq

theorem restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S K] [Algebra S L]
    [IsScalarTower S R K] [IsScalarTower S R L] (hxy : SpecializesOver R x y) :
    SpecializesOver S x y := by
  intro q
  simpa only [aeval_map_algebraMap] using hxy (map (algebraMap S R) q)

theorem extendScalars_of_isLocalization (hxy : SpecializesOver R x y) (N : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization N S] [Algebra S K] [Algebra S L]
    [IsScalarTower R S K] [IsScalarTower R S L] : SpecializesOver S x y := by
  intro q hq
  obtain ⟨n, hn, p, clear⟩ := q.exists_map_eq_smul N
  have at_y : MvPolynomial.aeval y p = 0 :=
    hxy p (by rw [← aeval_map_algebraMap S, clear, AlgHom.map_smul_of_tower, hq, smul_zero])
  rw [← aeval_map_algebraMap S, clear, AlgHom.map_smul_of_tower, ← algebraMap_smul S] at at_y
  exact (IsLocalization.map_units S ⟨n, hn⟩).smul_eq_zero.1 at_y

theorem exists_algHom (hxy : SpecializesOver R x y) :
    ∃ φ : Algebra.adjoin R (Set.range x) →ₐ[R] L,
      ∀ i, φ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = y i := by
  let π := (MvPolynomial.aeval (R := R) x).rangeRestrict
  have hπ : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  let φ := π.liftOfSurjective hπ (MvPolynomial.aeval y) fun q hq ↦ hxy q (congrArg Subtype.val hq)
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval R x).le), fun i ↦ ?_⟩
  calc φ _ = φ (π (X i)) := congrArg φ (Subtype.ext (aeval_X x i).symm)
    _ = y i := (AlgHom.liftOfSurjective_apply ..).trans (aeval_X y i)

theorem algebraicIndependent (hxy : SpecializesOver R x y) (hy : AlgebraicIndependent R y) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun q hq => hy.eq_zero_of_aeval_eq_zero q (hxy q hq)

theorem _root_.RingHom.map_aeval_int {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (x : τ → A) (P : MvPolynomial τ ℤ) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (φ ∘ x) P := by
  rw [map_aeval, RingHom.ext_int (φ.comp _) (algebraMap ℤ B)]
  rfl

theorem _root_.RingHom.map_aeval_rat {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A]
    [Algebra ℚ B] (φ : A →+* B) (x : τ → A) (P : MvPolynomial τ ℚ) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (φ ∘ x) P :=
  P.comp_aeval_apply x φ.toRatAlgHom

end SpecializesOver
