import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionDefs

open MvPolynomial

noncomputable section

def isDiscretelyValuedNorm (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ ϖ : K, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n

def interKerPartialEqSubfield : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (J : Set (Fin (d + 1))),
      {f : GaussCompletion K d | ∀ j ∈ J, gaussCompletionPderiv K d j f = 0} = omitVarsClosure K d J

def fullConstantsEqBase : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (f : GaussCompletion K d),
      (∀ j, gaussCompletionPderiv K d j f = 0) → ∃ c : K, f = gaussCompletionConst K d c

def polynomialOfPartialPowEqZero : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (j : Fin (d + 1)) (N : ℕ) (f : GaussCompletion K d),
      (gaussCompletionPderiv K d j)^[N] f = 0 →
        ∃ e : Fin N → GaussCompletion K d, (∀ i, e i ∈ omitVarsClosure K d {j}) ∧
          f = ∑ i, e i * gaussCompletionVar K d j ^ (i : ℕ)

def rationalOfSeparatelyRational : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (f : GaussCompletion K d),
      (∀ j : Fin (d + 1), ∃ P Q : Polynomial (GaussCompletion K d),
        (∀ i, P.coeff i ∈ omitVarsClosure K d {j}) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d {j}) ∧
        Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) →
      f ∈ Set.range (toGaussCompletion K d)

def partialsExtendToGalois : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (j : Fin (d + 1)),
      ∃ D' : Derivation ℤ HH HH, ∀ f : GaussCompletion K d,
        D' (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)

def momentsRationality : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
      [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH),
      (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) →
    ∀ (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH),
      Function.Injective u → (∀ y, u y 0 = 1) → (∀ y j, u y j ≠ 0) → (∀ y, M y ≠ 0) →
      (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm Y,
        ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y)) →
      (∀ y i k, D' i (M y * u y k) = D' k (M y * u y i)) →
      (∀ y i j k, D' i (u y j) * u y k = D' k (u y j) * u y i) →
    ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K), (∀ c j, x c j ≠ 0) →
      (∀ j k, ∑ y, M y * u y j * u y k = algebraMap _ HH
        (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) →
      (∀ m, ∃ r : MvRationalFunctionField K d,
          (∏ y, ∑ j, X j * C (u y j) : MvPolynomial (Fin (d + 1)) HH).coeff m =
            algebraMap _ HH (toGaussCompletion K d r)) ∧
      (∀ y j, ∃ p : Polynomial (MvRationalFunctionField K d), p ≠ 0 ∧
          (p.map ((algebraMap _ HH).comp (toGaussCompletion K d))).eval (u y j) = 0) ∧
      (∀ y, M y ∈ Subfield.closure
          (Set.range ((algebraMap _ HH).comp (toGaussCompletion K d)) ∪ Set.range (u y)))

end
