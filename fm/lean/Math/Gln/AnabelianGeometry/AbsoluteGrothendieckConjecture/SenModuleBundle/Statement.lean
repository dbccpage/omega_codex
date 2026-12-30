import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main

namespace AbsoluteGrothendieck.SenModuleBundle.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def taylorExpansionRingHom (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
    (∀ x y : S.Ainf, taylorExpansionAtChar S χ (x + y) = taylorExpansionAtChar S χ x + taylorExpansionAtChar S χ y) ∧
    (∀ x y : S.Ainf, taylorExpansionAtChar S χ (x * y) = taylorExpansionAtChar S χ x * taylorExpansionAtChar S χ y) ∧
    (∀ a (f : S.PS), taylorExpansionAtChar S χ (S.mono a f) = C (χ a) * S.expLin (S.lin a) * f) ∧
    (∀ n (x : S.Ainf), taylorExpansionAtChar S χ (Y.dA n x) = C ((p : Cp) ^ n) * pderiv (R := Cp) 0 (taylorExpansionAtChar S χ x))

def taylorDetectsDivisibility (S : W4Base p Cp G) (L : LeafData S) : Prop :=
  W4Norm S → ∀ n, L.n0 ≤ n → ∀ F ∈ S.A n ⊤,
    (∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) → X 0 ∣ taylorExpansionAtChar S χ F) →
      ∃ F' ∈ S.A n ⊤, F = S.mono 0 (X 0) * F'

def quotientsOfLocalNormalForm (S : W4Base p Cp G) : Prop :=
  ∀ (R : ℕ) (T g : Matrix (Fin R) (Fin R) S.PS) (Q : Finset (Fin R)), IsUnit g →
    g.map S.E + T * g = g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) →
    ∃ C C' : Matrix (Fin R) (Fin R) S.PS,
      senQuadraticRelation (X 0) T C ∧ senDerivativeRelation (X 0) (⇑(pderiv (R := Cp) (0 : Fin S.g))) T C C'

def divisionFromRestrictions {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ f : S.PS, (∀ r ∈ admissibleNormRadii Cp p, f ∈ tateAlgebraEqualRadius Cp S.g r) →
    (∃ n1, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ∃ F' ∈ S.A n ⊤, Y.jt n f = S.mono 0 (X 0) * F') →
    ∃ q : S.PS, (∀ r ∈ admissibleNormRadii Cp p, q ∈ tateAlgebraEqualRadius Cp S.g r) ∧ f = Y.sF * q

def firstQuotientExists {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  W4Norm S → ∃ C : Matrix (Fin D.R) (Fin D.R) S.PS,
    (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ senQuadraticRelation Y.sF D.T C

def secondQuotientExists {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  W4Norm S → ∀ C : Matrix (Fin D.R) (Fin D.R) S.PS,
    (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r) → senQuadraticRelation Y.sF D.T C →
    ∃ C' : Matrix (Fin D.R) (Fin D.R) S.PS,
      (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C' i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        senDerivativeRelation Y.sF (⇑Y.ds) D.T C C'

def idempotentTraceIdentities : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (R : ℕ) (s : A) (T C : Matrix (Fin R) (Fin R) A),
    s ≠ 0 → senQuadraticRelation s T C →
      T * C = C * T ∧ senBlockIdempotent s T C * senBlockIdempotent s T C = senBlockIdempotent s T C ∧ (senBlockIdempotent s T C).trace = (R : A)

def connectionPreservesSections {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ (R : ℕ) (T C C' : Matrix (Fin R) (Fin R) S.PS),
    (∀ r ∈ admissibleNormRadii Cp p, ∀ i j,
      T i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) →
    senQuadraticRelation Y.sF T C → senDerivativeRelation Y.sF (⇑Y.ds) T C C' →
    ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (senBlockIdempotent Y.sF T C) r,
      senBlockConnection (⇑Y.ds) Y.sF T C C' w ∈ idempotentBundleSections (senBlockIdempotent Y.sF T C) r

abbrev twistedCocycleMatrix {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) (σ : G) : Matrix (Fin (D.R + D.R)) (Fin (D.R + D.R)) S.PS :=
  senBlockCocycleMatrix (⇑Y.ds) (C (chiInvScalar S σ)) (D.U σ)

def twistedCocycleProperties {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  ∀ C C' : Matrix (Fin D.R) (Fin D.R) S.PS,
    (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) →
    senQuadraticRelation Y.sF D.T C → senDerivativeRelation Y.sF (⇑Y.ds) D.T C C' →
    twistedCocycleMatrix D 1 = 1 ∧
    (∀ σ ∈ D.H, ∀ τ ∈ D.H, twistedCocycleMatrix D (σ * τ) = twistedCocycleMatrix D σ * (twistedCocycleMatrix D τ).map (Y.act σ)) ∧
    ∀ r ∈ admissibleNormRadii Cp p, ∀ σ ∈ D.H, ∀ w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r,
      senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r ∧
      senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) (senBlockConnection (⇑Y.ds) Y.sF D.T C C' w) =
        (MvPowerSeries.C (chiInvScalar S σ) : S.PS) •
          senBlockConnection (⇑Y.ds) Y.sF D.T C C' (senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w)

def connectionIterateBound {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  W4Norm S → ∀ C C' : Matrix (Fin D.R) (Fin D.R) S.PS,
    (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) →
    senQuadraticRelation Y.sF D.T C → senDerivativeRelation Y.sF (⇑Y.ds) D.T C C' →
    ∃ la0 : ℝ, ∀ la : ℝ, la0 < la → ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r,
      ∃ K : ℝ, ∀ k : ℕ, vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] w) ≤ K * la ^ k

def senModuleBundleExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (L : LeafData S)
    (Y : leafFunctionData S L) (D : senModuleData S L Y),
    ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS,
      (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      senQuadraticRelation Y.sF D.T C ∧ senDerivativeRelation Y.sF (⇑Y.ds) D.T C C' ∧
      ∃ N : leafBundle S L Y, leafBundleRealizesSenData D C C' N

def senModuleLeafTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L), AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ D : senModuleData S L Y,
    ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
      leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def senModuleLeafTheoremCp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (L : LeafData (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p))
    (Y : leafFunctionData _ L) (D : senModuleData _ L Y),
    ∃ C C' : Matrix (Fin D.R) (Fin D.R) (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p).PS,
      ∃ N : leafBundle _ L Y, leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

end

end AbsoluteGrothendieck.SenModuleBundle.Stmt
