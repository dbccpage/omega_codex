import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MomentsStatements

open MvPolynomial

noncomputable section

def extensionConstHom (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] : K →+* HH :=
  (algebraMap (GaussCompletion K d) HH).comp (gaussCompletionConst K d)

def extensionVar (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (j : Fin (d + 1)) : HH :=
  algebraMap (GaussCompletion K d) HH (gaussCompletionVar K d j)

def isHyperplaneMomentData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  Function.Injective u ∧ (∀ y, u y 0 = 1) ∧ (∀ y j, u y j ≠ 0) ∧ (∀ y, M y ≠ 0) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm Y,
    ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y)) ∧
  (∀ y i k, D' i (M y * u y k) = D' k (M y * u y i)) ∧
  (∀ y i j k, D' i (u y j) * u y k = D' k (u y j) * u y i) ∧
  (∀ c j, x c j ≠ 0) ∧
  (∀ j k, ∑ y, M y * u y j * u y k = algebraMap _ HH
    (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) ∧
  (∀ y, ∑ j, extensionVar K d HH j * u y j = 0)

def sameZariskiComponent (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type}
    (u : Y → Fin (d + 1) → HH) (y y' : Y) : Prop :=
  ∀ P : MvPolynomial (Fin (d + 1)) K,
    eval₂ (extensionConstHom K d HH) (u y) P = 0 ↔ eval₂ (extensionConstHom K d HH) (u y') P = 0

def pointFieldTranscendenceDegreeOne : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH)
      (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
      (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
      isHyperplaneMomentData K d HH D' u M x →
      ∀ [Algebra K HH], (∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) →
      ∀ y, Algebra.trdeg K (IntermediateField.adjoin K (Set.range (u y))) = 1

def varsAlgIndependentOverPointField : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH)
      (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
      (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
      isHyperplaneMomentData K d HH D' u M x →
      ∀ [Algebra K HH], (∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) →
      ∀ y, IntermediateField.adjoin K (Set.range (extensionVar K d HH) ∪ Set.range (u y)) =
          IntermediateField.adjoin K
            (Set.range (fun l : Fin d => extensionVar K d HH l.succ) ∪ Set.range (u y)) ∧
        AlgebraicIndependent (IntermediateField.adjoin K (Set.range (u y)))
          (fun l : Fin d => extensionVar K d HH l.succ)

def hyperplaneSectionPoints₂ : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH)
      (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
      (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
      isHyperplaneMomentData K d HH D' u M x →
      ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (d + 1) → Ω), Q ≠ 0 →
        ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 →
        ∀ y, (∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
            eval₂ (extensionConstHom K d HH) (u y) P = 0 →
            eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) →
          ∃ (y' : Y) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y' j)

def weightFormPullback : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH)
      (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
      (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
      isHyperplaneMomentData K d HH D' u M x →
      ∀ y, ∃ H G V W : MvPolynomial (Fin (d + 1)) K, ∀ y', sameZariskiComponent K d HH u y y' →
        eval₂ (extensionConstHom K d HH) (u y') G ≠ 0 ∧ eval₂ (extensionConstHom K d HH) (u y') W ≠ 0 ∧
        ∀ i, M y' * u y' i =
          eval₂ (extensionConstHom K d HH) (u y') H / eval₂ (extensionConstHom K d HH) (u y') G *
            D' i (eval₂ (extensionConstHom K d HH) (u y') V / eval₂ (extensionConstHom K d HH) (u y') W)

def residueTraceFormula : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH)
      (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
      (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
      isHyperplaneMomentData K d HH D' u M x →
      ∀ (a : Fin (d + 1)) (n : ℕ) (μ : MvPolynomial (Fin (d + 1)) K), μ.IsHomogeneous n →
      ∀ w : Fin (d + 1) → K, ∃ P : Polynomial (MvRationalFunctionField K d),
        (∀ i, P.coeff i ∈ omitVarsSubfield K d {a}) ∧ (∀ i, n < i + 2 → P.coeff i = 0) ∧
        ∑ y, M y * eval₂ (extensionConstHom K d HH) (u y) μ * (∑ j, extensionConstHom K d HH (w j) * u y j) *
            u y a / u y a ^ n -
          algebraMap _ HH (∑ c, gaussCompletionConst K d (eval (x c) μ * (∑ j, w j * x c j) * x c a /
              x c a ^ n) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l) =
          algebraMap _ HH (toGaussCompletion K d
            (P.eval (algebraMap _ (MvRationalFunctionField K d) (X a : MvPolynomial (Fin (d + 1)) K))))

def visiblePointExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH]
      [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH],
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH)
      (u : Unit → Fin (1 + 1) → HH) (M : Unit → HH) (x : Fin 3 → Fin (1 + 1) → K),
      isHyperplaneMomentData K 1 HH D' u M x

end
