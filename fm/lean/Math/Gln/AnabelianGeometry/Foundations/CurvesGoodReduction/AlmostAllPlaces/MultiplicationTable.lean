import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement

noncomputable section

universe u

namespace PadicSections
namespace V

open B

abbrev MulTableVar (m : ℕ) : Type := Option (Fin (m + 1))

def MulTableRelations (R : Type*) [CommRing R] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    Ideal (MvPolynomial (MulTableVar m) R) :=
  Ideal.span (insert (MvPolynomial.X (some 0) - 1)
    (Set.range fun p : Fin (m + 1) × Fin (m + 1) =>
      MvPolynomial.X (some p.1) * MvPolynomial.X (some p.2) -
        ∑ k, (c p.1 p.2 k).eval₂ MvPolynomial.C (MvPolynomial.X none) * MvPolynomial.X (some k)))

abbrev MulTableRing (R : Type*) [CommRing R] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :=
  MvPolynomial (MulTableVar m) R ⧸ MulTableRelations R m c

def MulTableMonomial (R : Type*) [CommRing R] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R)
    (a : ℕ × Fin (m + 1)) : MulTableRing R m c :=
  Ideal.Quotient.mk _ (MvPolynomial.X none ^ a.1 * MvPolynomial.X (some a.2))

def MulTableGenericPoint (R : Type*) [CommRing R] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R)
    (v : MulTableVar m) : FractionRing (MulTableRing R m c) :=
  algebraMap (MulTableRing R m c) _ (Ideal.Quotient.mk (MulTableRelations R m c) (MvPolynomial.X v))

def MulTableDegreeCondition {R : Type*} [CommRing R] (m : ℕ) (d : Fin (m + 1) → ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) : Prop :=
  d 0 = 0 ∧ (∀ i, d i % (m + 1) = (i : ℕ)) ∧
    (∀ i j k, c i j k ≠ 0 → (m + 1) * (c i j k).natDegree + d k ≤ d i + d j) ∧
    ∀ i j, IsUnit (c i j (i + j)).leadingCoeff ∧
      (m + 1) * (c i j (i + j)).natDegree + d (i + j) = d i + d j

def PoleOrderGapCount {m : ℕ} (d : Fin (m + 1) → ℕ) : ℤ := ∑ i, ((d i / (m + 1) : ℕ) : ℤ)

def SatisfiesMulTable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S) : Prop :=
  om 0 = 1 ∧ ∀ i j, om i * om j = ∑ k, (c i j k).eval₂ φ x * om k

def MulTableEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} (x : S)
    (om : Fin (m + 1) → S) (p : ℕ × Fin (m + 1) →₀ R) : S :=
  p.sum fun a r => φ r * (x ^ a.1 * om a.2)

def UnitsClosureSubring {L : Type u} [Field L] (Z : Finset L) : Subring L :=
  Subring.closure ((Z : Set L) ∪ (fun z => z⁻¹) '' (Z : Set L))

structure DegreeOnePlaceMulTable (L FL : Type u) [Field L] [Field FL] [Algebra L FL] (T : Finset FL) where
  m : ℕ
  x : FL
  om : Fin (m + 1) → FL
  d : Fin (m + 1) → ℕ
  Z : Finset L
  c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial (UnitsClosureSubring Z)
  zero_notMem : (0 : L) ∉ Z
  deg : MulTableDegreeCondition m d c
  rel : SatisfiesMulTable ((algebraMap L FL).comp (UnitsClosureSubring Z).subtype) c x om
  indep : LinearIndependent L (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)
  gen : IntermediateField.adjoin L (insert x (Set.range om)) = ⊤
  fibre : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : UnitsClosureSubring Z →+* K),
    IsDomain (MulTableRing K m fun i j k => (c i j k).map φ) ∧
      IsIntegrallyClosed (MulTableRing K m fun i j k => (c i j k).map φ)
  rep : ∀ f ∈ T, ∃ p q : ℕ × Fin (m + 1) →₀ UnitsClosureSubring Z, (∃ a, IsUnit (p a)) ∧ (∃ a, IsUnit (q a)) ∧
    f * MulTableEval ((algebraMap L FL).comp (UnitsClosureSubring Z).subtype) x om q =
      MulTableEval ((algebraMap L FL).comp (UnitsClosureSubring Z).subtype) x om p

def MulTableExists : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → (∃ V : HPlace L FL, V.deg = 1) → ∀ T : Finset FL, (0 : FL) ∉ T →
      Nonempty (DegreeOnePlaceMulTable L FL T)

def MemAlmostAllValuationRings : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (z : L), {O : ValuationSubring L | z ∉ O}.Finite

def ResidueFieldIsAlgClosed₂ : Prop :=
  ∀ (E : Type u) [Field E] [IsAlgClosed E] (O : ValuationSubring E),
    IsAlgClosed (IsLocalRing.ResidueField O)

def MulTableMonomialsIndependent : Prop :=
  ∀ (L FL : Type u) [Field L] [Field FL] [Algebra L FL] (T : Finset FL) (D : DegreeOnePlaceMulTable L FL T)
    (K : Type u) [Field K] (φ : UnitsClosureSubring D.Z →+* K),
    LinearIndependent K (MulTableMonomial K D.m fun i j k => (D.c i j k).map φ)

def MulTableNormalityLemma : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (m : ℕ) (d : Fin (m + 1) → ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K), MulTableDegreeCondition m d c →
    IsIntegrallyClosed (MulTableRing K m c) →
    ∀ (F' : Type u) [Field F'] [Algebra K F'] (x : F') (om : Fin (m + 1) → F'),
      SatisfiesMulTable (algebraMap K F') c x om →
      LinearIndependent K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) →
      IntermediateField.adjoin K (insert x (Set.range om)) = ⊤ →
      IsFunField K F' ∧ IsGenus K F' (PoleOrderGapCount d) ∧ Transcendental K x ∧
        Module.finrank (IntermediateField.adjoin K ({x} : Set F')) F' = m + 1

def MulTableGaussValuation : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O) (x : F) (om : Fin (m + 1) → F),
    SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om →
    LinearIndependent E (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) →
    IntermediateField.adjoin E (insert x (Set.range om)) = ⊤ →
    IsDomain (MulTableRing (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O)) →
    LinearIndependent (IsLocalRing.ResidueField O)
      (MulTableMonomial (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O)) →
    ∃ (A : ValuationSubring F) (hx : x ∈ A) (hom : ∀ i, om i ∈ A)
      (res : A →+* FractionRing (MulTableRing (IsLocalRing.ResidueField O) m
        fun i j k => (c i j k).map (IsLocalRing.residue O))),
      (∀ e : E, algebraMap E F e ∈ A ↔ e ∈ O) ∧
      (∀ a : F, ∃ e : E, A.valuation a = A.valuation (algebraMap E F e)) ∧
      Function.Surjective res ∧ (∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) ∧
      (∀ (e : E) (he : e ∈ O) (h : algebraMap E F e ∈ A), res ⟨algebraMap E F e, h⟩ =
        algebraMap (IsLocalRing.ResidueField O) _ (IsLocalRing.residue O ⟨e, he⟩)) ∧
      res ⟨x, hx⟩ = MulTableGenericPoint _ m _ none ∧
      (∀ i, res ⟨om i, hom i⟩ = MulTableGenericPoint _ m _ (some i)) ∧
      ∀ p : ℕ × Fin (m + 1) →₀ O, (∃ a, IsUnit (p a)) →
        MulTableEval ((algebraMap E F).comp (algebraMap O E)) x om p ∈ A ∧
          A.valuation (MulTableEval ((algebraMap E F).comp (algebraMap O E)) x om p) = 1

def GaussValuationUniqueExtension : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb)
    (x : F), G.NoDefectBy x → ∀ B : ValuationSubring F, (∀ e : E, algebraMap E F e ∈ B ↔ e ∈ O) →
    (∀ p : Polynomial O, (∃ i, IsUnit (p.coeff i)) →
      B.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x) = 1) → B = G.A

def GaussValuationOfTranscendentalRed : Prop :=
  ∀ (L : Type u) [Field L] (FL : Type u) [Field FL] [Algebra L FL] (E : Type u) [Field E]
    [Algebra L E] (F : Type u) [Field F] [Algebra E F] [Algebra FL F],
    (∀ e : L, algebraMap FL F (algebraMap L FL e) = algebraMap E F (algebraMap L E e)) →
    ∀ (O : ValuationSubring E) (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (G : GoodRed E O F Fb) (x : FL), algebraMap FL F x ∈ G.A →
    Transcendental (IsLocalRing.ResidueField O) (G.red (algebraMap FL F x)) →
    (∀ e : O, ∃ p : Polynomial (O.comap (algebraMap L E)), p.Monic ∧
      O.valuation (p.eval₂ ((algebraMap L E).comp (algebraMap (O.comap (algebraMap L E)) L))
        (e : E)) < 1) →
    ∀ B : ValuationSubring F, (∀ e : E, algebraMap E F e ∈ B ↔ e ∈ O) →
      (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) →
      ∀ p : Polynomial O, (∃ i, IsUnit (p.coeff i)) →
        B.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) (algebraMap FL F x)) = 1

end V
end PadicSections
