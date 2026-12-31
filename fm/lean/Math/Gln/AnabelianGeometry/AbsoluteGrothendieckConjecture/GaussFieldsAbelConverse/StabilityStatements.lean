import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.KummerClassStatement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

def DegLe {k : Type} [Field k] {g : ℕ} (d : ℕ) (P : MvPolynomial (Fin g) k) : Prop :=
  ∀ i : Fin g, P.degreeOf i ≤ d

def IsMonicWeightedDegreeLe {k : Type} [Field k] {g : ℕ} (d : ℕ) (χ : Polynomial (MvPolynomial (Fin g) k)) : Prop :=
  χ.Monic ∧ ∀ j : ℕ, DegLe ((χ.natDegree - j) * d) (χ.coeff j)

def HasDegreeAtMost {k L : Type} [Field k] [Field L] {g : ℕ} (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ)
    (z : L) : Prop :=
  ∃ χ : Polynomial (MvPolynomial (Fin g) k), IsMonicWeightedDegreeLe d χ ∧ χ.eval₂ φ z = 0

def WeightedDegreeRules : Prop :=
  ∀ (k L : Type) [Field k] [Field L] (g : ℕ) (φ : MvPolynomial (Fin g) k →+* L),
    Function.Injective φ →
    (∀ (d : ℕ) (z z' : L), HasDegreeAtMost φ d z → HasDegreeAtMost φ d z' → HasDegreeAtMost φ d (z + z')) ∧
    (∀ (d e : ℕ) (z z' : L), HasDegreeAtMost φ d z → HasDegreeAtMost φ e z' → HasDegreeAtMost φ (d + e) (z * z')) ∧
    (∀ (d : ℕ) (P : MvPolynomial (Fin g) k), HasDegreeAtMost φ d (φ P) ↔ DegLe d P) ∧
    (∀ (d e : ℕ) (z : L), d ≤ e → HasDegreeAtMost φ d z → HasDegreeAtMost φ e z) ∧
    (∀ (z : L) (χ : Polynomial (MvPolynomial (Fin g) k)), χ.Monic → χ.eval₂ φ z = 0 →
      ∃ c : ℕ, HasDegreeAtMost φ c z) ∧
    (∀ (d : ℕ) (z : L) (χ : Polynomial (MvPolynomial (Fin g) k)), HasDegreeAtMost φ d z → χ.Monic →
      χ.eval₂ φ z = 0 →
      (∀ q : Polynomial (MvPolynomial (Fin g) k), q ≠ 0 → q.eval₂ φ z = 0 →
        χ.natDegree ≤ q.natDegree) → IsMonicWeightedDegreeLe d χ)

def Cnt {k L : Type} [Field k] [Field L] {g : ℕ} (φ : MvPolynomial (Fin g) k →+* L) (f : ℕ) :
    Prop :=
  ∃ c : ℕ, ∀ (d N : ℕ) (z : Fin N → L),
    (∀ a : Fin N → k, ∑ i, φ (MvPolynomial.C (a i)) * z i = 0 → a = 0) →
    (∀ i, HasDegreeAtMost φ d (z i)) → N ≤ f * (d + c) ^ g

def SeparableExtensionCount : Prop :=
  ∀ (k L : Type) [Field k] [Field L] (g : ℕ) [Algebra (FractionRing (MvPolynomial (Fin g) k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin g) k)) L]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin g) k)) L],
    Cnt ((algebraMap (FractionRing (MvPolynomial (Fin g) k)) L).comp
        (algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k))))
      (Module.finrank (FractionRing (MvPolynomial (Fin g) k)) L)

def OrbitCountBound : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [PerfectField k] (g : ℕ)
    (φ : MvPolynomial (Fin g) k →+* L) (f : ℕ), Function.Injective φ →
    (∀ b : Fin (f + 1) → L, ∃ P : Fin (f + 1) → MvPolynomial (Fin g) k, P ≠ 0 ∧
      ∑ i, φ (P i) * b i = 0) → Cnt φ f

def OrthonormalBasisOfNormingFunctionals : Prop :=
  ∀ (CC : Type) [NormedField CC] [IsUltrametricDist CC] (C : Subfield CC) (V : Submodule C CC),
    FiniteDimensional C V →
    (∀ z : V, ∃ l : V →ₗ[C] C, (∀ w : V, ‖((l w : C) : CC)‖ ≤ ‖(w : CC)‖) ∧
      ‖((l z : C) : CC)‖ = ‖(z : CC)‖) →
    ∃ b : Fin (Module.finrank C V) → CC, (∀ i, b i ∈ V ∧ ‖b i‖ = 1) ∧
      ∀ (a : Fin (Module.finrank C V) → C) (i : Fin (Module.finrank C V)),
        ‖(a i : CC)‖ ≤ ‖∑ j, (a j : CC) * b j‖

def ExtensionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (K K' L : Subfield CC) (φ : L →+* CC),
    ‖(p : CC)‖ = (p : ℝ)⁻¹ → K ≤ L → IsClosed (K : Set CC) →
    closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ → closure {s : CC | isAlgebraicOverSubfield K' s} = Set.univ →
    (∀ z ∈ L, isAlgebraicOverSubfield K z) → (∀ a : L, (a : CC) ∈ K → ‖φ a‖ = ‖(a : CC)‖) →
    (∀ b ∈ K', ∃ a : L, (a : CC) ∈ K ∧ φ a = b) →
    ∃ σ : CC ≃+* CC, (∀ c : CC, ‖σ c‖ = ‖c‖) ∧ ∀ z : L, σ (z : CC) = φ z

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

def ev (S : gaussFieldSetting p CC) : MvPolynomial (Fin S.g) S.C' →+* CC :=
  MvPolynomial.eval₂Hom S.C'.subtype S.y

def Pres (S : gaussFieldSetting p CC) (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')) : Prop :=
  F.Monic ∧ F.eval₂ (ev S) x = 0 ∧
    ∀ q : Polynomial CC, q ≠ 0 → (∀ n, q.coeff n ∈ S.FF0) → q.eval x = 0 →
      F.natDegree ≤ q.natDegree

def KrasnerGenerator : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (E' : Subfield CC) (T : Finset CC), S.FF ≤ E' → finsetAlgebraicOver S.FF T →
    (E' : Set CC) ⊆ closure (Subfield.closure ((S.FF : Set CC) ∪ (T : Set CC)) : Set CC) →
    ∃ (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), Pres S x F ∧
      E' = Subfield.closure ((S.FF0 : Set CC) ∪ {x})

def MinpolyCoeffBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), Pres S x F →
    ∃ c : ℕ, ∀ (d : ℕ) (Z : Polynomial (MvPolynomial (Fin S.g) S.C')),
      (∀ j, DegLe d (Z.coeff j)) → Z.natDegree < F.natDegree →
      ∃ χ : Polynomial (MvPolynomial (Fin S.g) S.C'), IsMonicWeightedDegreeLe (d + c) χ ∧ 0 < χ.natDegree ∧
        F ∣ χ.comp Z ∧
        (∀ j, ‖ev S (χ.coeff j)‖ ≤ ‖Z.eval₂ (ev S) x‖ ^ (χ.natDegree - j)) ∧
        ‖ev S (χ.coeff 0)‖ = ‖Z.eval₂ (ev S) x‖ ^ χ.natDegree

def PointEvalNormNonincreasing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), Pres S x F →
    ∀ Z : Polynomial (MvPolynomial (Fin S.g) S.C'), Z.natDegree < F.natDegree →
      ∃ (η : Fin S.g → S.C') (ξ : S.C'),
        ‖((Z.eval₂ (MvPolynomial.eval η) ξ : S.C') : CC)‖ = ‖Z.eval₂ (ev S) x‖ ∧
        ∀ Z' : Polynomial (MvPolynomial (Fin S.g) S.C'), Z'.natDegree < F.natDegree →
          ‖((Z'.eval₂ (MvPolynomial.eval η) ξ : S.C') : CC)‖ ≤ ‖Z'.eval₂ (ev S) x‖

def ResInd (S : gaussFieldSetting p CC) {n : ℕ} (b : Fin n → CC) : Prop :=
  (∀ i, ‖b i‖ ≤ 1) ∧ ∀ P : Fin n → MvPolynomial (Fin S.g) S.C', (∀ i, ‖ev S (P i)‖ ≤ 1) →
    ‖∑ i, ev S (P i) * b i‖ < 1 → ∀ i, ‖ev S (P i)‖ < 1

def DegreeLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), Pres S x F →
    ∃ b : Fin F.natDegree → CC, (∀ i, b i ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {x})) ∧
      ResInd S b

def OrthonormalBasisOfIndependentResidues : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), Pres S x F →
    ∀ b : Fin F.natDegree → CC, (∀ i, b i ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {x})) →
      ResInd S b → (∀ i, ‖b i‖ = 1) ∧
      ∀ z ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {x}), ∃ a : Fin F.natDegree → CC,
        (∀ i, a i ∈ S.FF0 ∧ ‖a i‖ ≤ ‖z‖) ∧ z = ∑ i, a i * b i

end AbsoluteGrothendieck.GaussFieldAbelConverse

end
