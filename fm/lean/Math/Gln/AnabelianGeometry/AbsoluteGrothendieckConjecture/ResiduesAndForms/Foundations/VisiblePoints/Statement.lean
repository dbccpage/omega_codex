import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

abbrev pointFunctionField (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) : IntermediateField K HH :=
  IntermediateField.adjoin K (Set.range v)

def coordinateGenerator (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (j : Fin n) : pointFunctionField K HH v :=
  ⟨v j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩

def coordinatePairing (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (w : Fin n → K) : pointFunctionField K HH v :=
  ∑ j, algebraMap K (pointFunctionField K HH v) (w j) * coordinateGenerator K HH v j

def isPullbackCoeff (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (δ : Derivation ℤ HH HH)
    (ℓ : KaehlerDifferential K (pointFunctionField K HH v) →ₗ[pointFunctionField K HH v] HH) : Prop :=
  ∀ f : pointFunctionField K HH v, ℓ (KaehlerDifferential.D K (pointFunctionField K HH v) f) = δ (f : HH)

def areProportional {HH : Type} [Field HH] {n : ℕ} (a b : Fin n → HH) : Prop :=
  ∃ c : HH, c ≠ 0 ∧ ∀ j, a j = c * b j

def isHomogeneousMvIdeal {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∀ P ∈ p, ∀ m : ℕ, homogeneousComponent m P ∈ p

def nonzeroCoordinateBasisChange : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (HH : Type) [Field HH] [Algebra K HH] (n : ℕ) (I : Type) [Fintype I] (v : I → Fin n → HH) (hv : ∀ i, v i ≠ 0),
    ∃ g : Matrix (Fin n) (Fin n) K, (∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) ∧
      ∀ i j, ∑ l, algebraMap K HH (g j l) * v i l ≠ 0

def linearSubstitutionAut : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1),
    ∃ φ : GaussCompletion K d ≃+* GaussCompletion K d, Continuous φ ∧ (∀ f, ‖φ f‖ = ‖f‖) ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (g j l) * gaussCompletionVar K d l) ∧
      ∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j f)

def formCoeffData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  (∀ i, (∀ j k, E i j k = 0) ∨
      (ρ i ≠ 0 ∧ (∀ j k, E i j k = ρ i * yv i j * yv i k) ∧ (∀ j, yv i j ≠ 0) ∧
        ∑ j, extensionVar K d HH j * yv i j = 0 ∧
        (∀ j k l, D' l (E i j k) = D' k (E i j l)) ∧
        (∀ j k l, D' l (yv i j / yv i 0) * yv i k = D' k (yv i j / yv i 0) * yv i l))) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) ∧
  (∀ c j, x c j ≠ 0) ∧
  (∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))

open scoped Classical in
def coordinateDataOfForms : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH) (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hdat : formCoeffData K d HH D' m E yv ρ x),
    ∃ (Y : Type) (_ : Fintype Y) (u : Y → Fin (d + 1) → HH) (M : Y → HH),
      isHyperplaneMomentData K d HH D' u M x ∧
      (∀ y j k, ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) (u y)
          then extensionConstHom K d HH (m i) * E i j k else 0) = M y * u y j * u y k) ∧
      (∀ v : Fin (d + 1) → HH, v ≠ 0 → (∀ y, ¬ areProportional v (u y)) → ∀ j k,
        ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) v
          then extensionConstHom K d HH (m i) * E i j k else 0) = 0)

def formCoeffDataNonzeroExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH],
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Unit → K)
      (E : Unit → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Unit → Fin (1 + 1) → HH) (ρ : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K),
      formCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E () j k ≠ 0) ∧ m () ≠ 0

def rawFormCoeffData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  (∀ i, (∀ j k, E i j k = 0) ∨
      (ρ i ≠ 0 ∧ (∀ j k, E i j k = ρ i * yv i j * yv i k) ∧ yv i ≠ 0 ∧
        ∑ j, extensionVar K d HH j * yv i j = 0 ∧
        (∀ j k l, D' l (E i j k) = D' k (E i j l)) ∧
        (∀ j k l n, yv i n ≠ 0 →
          D' l (yv i j / yv i n) * yv i k = D' k (yv i j / yv i n) * yv i l))) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) ∧
  (∀ c, x c ≠ 0) ∧
  (∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))

def basisChangeTransport : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH) (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hdat : rawFormCoeffData K d HH D' m E yv ρ x) (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) (hy : ∀ i, (∃ j k, E i j k ≠ 0) → ∀ j, ∑ l, extensionConstHom K d HH (h j l) * yv i l ≠ 0) (hxc : ∀ c j, ∑ l, h j l * x c l ≠ 0) (φ : GaussCompletion K d ≃+* GaussCompletion K d) (hφc : Continuous φ) (hφκ : ∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) (hφθ : ∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l) (hφD : ∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionPderiv K d j f)),
    ∃ (HH' : Type) (_ : Field HH') (_ : Algebra (GaussCompletion K d) HH')
      (_ : FiniteDimensional (GaussCompletion K d) HH') (_ : IsGalois (GaussCompletion K d) HH')
      (ψ : HH ≃+* HH'), (∀ f, ψ (algebraMap _ HH f) = algebraMap _ HH' (φ.symm f)) ∧
      ∃ D'' : Fin (d + 1) → Derivation ℤ HH' HH',
        (∀ j z, D'' j (ψ z) = ψ (∑ l, extensionConstHom K d HH (h j l) * D' l z)) ∧
        formCoeffData K d HH' D'' m
          (fun i j k => ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') *
            E i j' k'))
          (fun i j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) (fun i => ψ (ρ i))
          (fun c j => ∑ l, h j l * x c l)

def rawFormCoeffDataExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH],
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Unit → K)
      (E : Unit → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Unit → Fin (1 + 1) → HH) (ρ : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K),
      rawFormCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E () j k ≠ 0) ∧ ∃ c j, x c j = 0

def inverseCongruentOne : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) (h : Matrix (Fin n) (Fin n) K) (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1),
    IsUnit h.det ∧ ∀ j l, ‖h⁻¹ j l - if j = l then 1 else 0‖ < 1

open scoped Classical in
def coordinateDataOfRawForms : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH) (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hdat : rawFormCoeffData K d HH D' m E yv ρ x),
    ∃ (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K), (∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) ∧
    ∃ (φ : GaussCompletion K d ≃+* GaussCompletion K d), Continuous φ ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l) ∧
      (∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionPderiv K d j f)) ∧
    ∃ (HH' : Type) (_ : Field HH') (_ : Algebra (GaussCompletion K d) HH')
      (_ : FiniteDimensional (GaussCompletion K d) HH') (_ : IsGalois (GaussCompletion K d) HH')
      (ψ : HH ≃+* HH'), (∀ f, ψ (algebraMap _ HH f) = algebraMap _ HH' (φ.symm f)) ∧
    ∃ D'' : Fin (d + 1) → Derivation ℤ HH' HH',
      (∀ j z, D'' j (ψ z) = ψ (∑ l, extensionConstHom K d HH (h j l) * D' l z)) ∧
    ∃ (Y : Type) (_ : Fintype Y) (u : Y → Fin (d + 1) → HH') (M : Y → HH'),
      isHyperplaneMomentData K d HH' D'' u M (fun c j => ∑ l, h j l * x c l) ∧
      (∀ y j k, ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) (u y)
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = M y * u y j * u y k) ∧
      (∀ v : Fin (d + 1) → HH', v ≠ 0 → (∀ y, ¬ areProportional v (u y)) → ∀ j k,
        ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) v
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = 0)

def oppositeFormsExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH],
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Fin 2 → K)
      (E : Fin 2 → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Fin 2 → Fin (1 + 1) → HH)
      (ρ : Fin 2 → HH) (x : Fin 0 → Fin (1 + 1) → K),
      formCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E 0 j k ≠ 0) ∧ (∀ j k, E 1 j k = - E 0 j k) ∧
      ∀ i, m i ≠ 0

def visiblePointClosureIsCurve : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y),
    ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸
      RingHom.ker (eval₂Hom (extensionConstHom K d HH) (u y))) = 1

def formPullbackExists : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y) (i : Fin (d + 1)),
    ∃ ℓ : KaehlerDifferential K (pointFunctionField K HH (u y)) →ₗ[pointFunctionField K HH (u y)] HH,
      isPullbackCoeff K HH (u y) (D' i) ℓ

def formPullbackInjective : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y) (ν : KaehlerDifferential K (pointFunctionField K HH (u y))) (hν : ∀ i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ → ℓ ν = 0),
    ν = 0

def componentFormsPullback : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c),
    ∃ ω : ∀ y : Y, (Fin (d + 1) → K) →ₗ[K] KaehlerDifferential K (pointFunctionField K HH (u y)),
      (∀ y w w', coordinatePairing K HH (u y) w' • ω y w = coordinatePairing K HH (u y) w • ω y w') ∧
      (∀ y w, ω y w = 0 ↔ coordinatePairing K HH (u y) w = 0) ∧
      (∀ y w i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ →
        ℓ (ω y w) = M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i) ∧
      (∀ y y' (e : pointFunctionField K HH (u y) ≃ₐ[K] pointFunctionField K HH (u y')),
        (∀ j, e (coordinateGenerator K HH (u y) j) = coordinateGenerator K HH (u y') j) →
        ∀ w g v, ω y w = g • KaehlerDifferential.D K (pointFunctionField K HH (u y)) v →
          ω y' w = e g • KaehlerDifferential.D K (pointFunctionField K HH (u y')) (e v))

def VisiblePointCurveUniqueness : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) (Z : Finset (Ideal (MvPolynomial (Fin (d + 1)) K))) (hZ : ∀ p ∈ Z, p.IsPrime ∧ isHomogeneousMvIdeal p ∧ ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ p) = 2) (hpts : ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (d + 1) → Ω), Q ≠ 0 → ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 → ((∃ p ∈ Z, ∀ P ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) ↔ ∃ (y : Y) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y j))) (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K) (hP : P.IsHomogeneous n),
    (∀ p ∈ Z, P ∈ p) ↔ ∀ y, eval₂ (extensionConstHom K d HH) (u y) P = 0

def curveUniquenessExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH],
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (u : Unit → Fin (1 + 1) → HH) (M : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K), isHyperplaneMomentData K 1 HH D' u M x ∧
      (∀ p ∈ ({⊥} : Finset (Ideal (MvPolynomial (Fin (1 + 1)) K))),
        p.IsPrime ∧ isHomogeneousMvIdeal p ∧ ringKrullDim (MvPolynomial (Fin (1 + 1)) K ⧸ p) = 2) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (1 + 1) → Ω), Q ≠ 0 →
        ∑ j, algebraMap HH Ω (extensionVar K 1 HH j) * Q j = 0 →
        ((∃ p ∈ ({⊥} : Finset (Ideal (MvPolynomial (Fin (1 + 1)) K))),
            ∀ P ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K 1 HH)) Q P = 0) ↔
          ∃ (y : Unit) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y j))

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
