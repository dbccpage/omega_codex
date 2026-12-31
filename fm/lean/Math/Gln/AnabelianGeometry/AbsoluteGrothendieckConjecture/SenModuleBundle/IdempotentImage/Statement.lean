import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

def firstHalfCoords {A : Type*} {R : ℕ} (v : Fin (R + R) → A) : Fin R → A := fun i => v (Fin.castAdd R i)

def lastHalfCoords {A : Type*} {R : ℕ} (v : Fin (R + R) → A) : Fin R → A := fun i => v (Fin.natAdd R i)

def idempotentFixedIff : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (R : ℕ) (s : A) (T C : Matrix (Fin R) (Fin R) A)
    (v : Fin (R + R) → A), s ≠ 0 → senQuadraticRelation s T C →
    ((senBlockIdempotent s T C).mulVec v = v ↔ s • lastHalfCoords v = (1 - T).mulVec (firstHalfCoords v))

def idempotentCommutation : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (R : ℕ) (s : A) (T C : Matrix (Fin R) (Fin R) A),
    s ≠ 0 → senQuadraticRelation s T C → T * C = C * T ∧ senBlockIdempotent s T C * senBlockIdempotent s T C = senBlockIdempotent s T C

def connectionPreservesFixed : Prop :=
  ∀ (K A : Type) [CommRing K] [CommRing A] [IsDomain A] [Algebra K A] (d : Derivation K A A)
    (R : ℕ) (s : A) (T C C' : Matrix (Fin R) (Fin R) A) (v : Fin (R + R) → A),
    s ≠ 0 → d s = 1 → senQuadraticRelation s T C → senDerivativeRelation s d T C C' → (senBlockIdempotent s T C).mulVec v = v →
    (senBlockIdempotent s T C).mulVec (senBlockConnection d s T C C' v) = senBlockConnection d s T C C' v ∧
      firstHalfCoords (senBlockConnection d s T C C' v) = (fun i => d (firstHalfCoords v i)) - lastHalfCoords v

def twistMapsIntoFixed : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (d : A → A) (R : ℕ) (s a c : A)
    (T C T' U : Matrix (Fin R) (Fin R) A) (x : Fin (R + R) → A),
    s ≠ 0 → a * c = 1 → senQuadraticRelation s T C → U * T' = s • U.map d + T * U →
    (a * s) • lastHalfCoords x = (1 - T').mulVec (firstHalfCoords x) →
    (senBlockIdempotent s T C).mulVec ((senBlockCocycleMatrix d c U).mulVec x) = (senBlockCocycleMatrix d c U).mulVec x

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def actionScalesByCharacter {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ σ : G, Y.act σ Y.sF = MvPowerSeries.C (S.ι (S.chi σ : ℤ_[p])) * Y.sF

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
