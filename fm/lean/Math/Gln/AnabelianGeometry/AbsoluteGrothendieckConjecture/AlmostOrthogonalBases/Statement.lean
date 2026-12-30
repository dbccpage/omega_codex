import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries

noncomputable section

section Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def isClosureOfRationalFunctions (S : W4Base p Cp G) : Prop :=
  ∀ x ∈ S.F', ∀ ε : ℝ, 0 < ε → ∃ P Q : MvPolynomial (Fin (S.d + 1)) Cp,
    (∀ I, P.coeff I ∈ S.C) ∧ (∀ I, Q.coeff I ∈ S.C) ∧ MvPolynomial.eval S.ta Q ≠ 0 ∧
    ‖x - MvPolynomial.eval S.ta P / MvPolynomial.eval S.ta Q‖ < ε

def liesOverHodgeTateData (S : W4Base p Cp G) : Prop :=
  ∃ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), Nonempty (baseLyingOverHodgeTateDatum d e act c up S)

structure admissibleBase (S : W4Base p Cp G) : Prop where
  isOver : liesOverHodgeTateData S
  hnorm : W4Norm S
  s_dominant : S.sDom
  tmono : S.taAreMonomialVariables
  normPointCoordEqOne : ∀ j, ‖S.ta j‖ = 1
  closure_generated : isClosureOfRationalFunctions S

def entrywiseAction (S : W4Base p Cp G) (σ : G) {Q : ℕ} (v : Fin Q → S.Ainf) : Fin Q → S.Ainf :=
  fun i => ainfAction S σ (v i)

def triangularCombination (S : W4Base p Cp G) {m Q : ℕ} (U : Fin m → Fin m → S.PS) (e : Fin m → Fin Q → S.Ainf)
    (k : Fin m) : Fin Q → S.Ainf :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), S.mono 0 (U i k) • e i

def matrixGaussNorm (S : W4Base p Cp G) {m : ℕ} (M : Matrix (Fin m) (Fin m) S.PS) : ℝ :=
  ⨆ i, ⨆ j, S.gauss (M i j)

end Defs

def uniformCoboundaryBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S → 3 ≤ p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ (H : Subgroup G), IsOpen (H : Set G) →
    ∃ cR : ℝ, ∀ a : padicRationalSpace p S.h, a ∉ S.T →
    ∀ g ∈ S.PolydiscTateAlgebra (S.fix H), ∀ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, S.act σ a - a ∈ S.T →
        S.gauss (S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ a - a)) * k - g * S.semilinearActPowerSeries σ k) ≤
          ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k)) →
      S.gauss g ≤ (p : ℝ) ^ cR * ε * S.gauss k

def invariantAlmostOrthogonalBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S → 3 ≤ p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → gaussFieldComponentBound S → ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ m : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
    ∀ (Q : ℕ) (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (e : Fin m → Fin Q → S.Ainf),
      (∀ σ ∈ H, ∀ i j, Ut σ i j ∈ S.A n S.F') →
      (∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, (∀ i, v i ∈ S.A n S.F') →
        vectorSpectralNorm S ((Ut σ).mulVec (entrywiseAction S σ v)) = vectorSpectralNorm S v) →
      (∀ k i, e k i ∈ S.A n S.F') →
      (∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∑ k, la k • e k = 0 → la = 0) →
      (∀ σ ∈ H, ∀ k, (Ut σ).mulVec (entrywiseAction S σ (e k)) = e k) →
      ∃ U : Fin m → Fin m → S.PS, (∀ i k, U i k ∈ S.PolydiscTateAlgebra S.F') ∧ (∀ k, U k k ≠ 0) ∧
        ∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') →
          ∀ k, S.snorm (la k) * vectorSpectralNorm S (triangularCombination S U e k) ≤
            C * vectorSpectralNorm S (∑ j, la j • triangularCombination S U e j)

def gramMatrixBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S →
    gaussFieldComponentBound S → ∀ (m Q Q' : ℕ) (C c R : ℝ), 0 < c → ∃ C' : ℝ, ∀ n : ℕ,
    S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (w : Fin m → Fin Q → S.Ainf) (w' : Fin m → Fin Q' → S.Ainf)
      (Bn : Matrix (Fin Q) (Fin Q') S.Ainf) (Gr : Matrix (Fin m) (Fin m) S.PS),
      (∀ i j, w i j ∈ S.A n S.F') → (∀ i j, w' i j ∈ S.A n S.F') →
      (∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
        (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w i) ∧
        vectorSpectralNorm S (∑ i, la i • w i) ≤ ⨆ i, S.snorm (la i)) →
      (∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
        (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w' i) ∧
        vectorSpectralNorm S (∑ i, la i • w' i) ≤ ⨆ i, S.snorm (la i)) →
      (∀ j l, Bn j l ∈ S.A n ⊤ ∧ S.snorm (Bn j l) ≤ (p : ℝ) ^ n * R) →
      (∀ i k, Gr i k ∈ S.PolydiscTateAlgebra S.F') →
      (∀ i k, S.mono 0 (Gr i k) = ∑ j, ∑ l, w i j * Bn j l * w' k l) →
      (∃ y ∈ S.A n S.F', S.mono 0 Gr.det * y = 1) →
      (∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
        ∃ mu : Fin m → S.Ainf, (∀ k, mu k ∈ S.A n S.F') ∧ ∃ de ∈ S.PolydiscTateAlgebra S.F', de ≠ 0 ∧
          vectorSpectralNorm S (∑ k, mu k • w' k) ≤ C * S.gauss de ∧
          c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, la i • w i) * S.gauss de ≤
            S.snorm (∑ j, ∑ l, (∑ i, la i • w i) j * Bn j l * (∑ k, mu k • w' k) l)) →
      ∃ Gi : Matrix (Fin m) (Fin m) S.PS, (∀ i k, Gi i k ∈ S.PolydiscTateAlgebra S.F') ∧ Gr * Gi = 1 ∧ Gi * Gr = 1 ∧
        matrixGaussNorm S Gr ≤ C' * (p : ℝ) ^ n ∧ matrixGaussNorm S Gi ≤ C' * ((p : ℝ) ^ n)⁻¹ ∧
        (∀ i k, ‖constantCoeff (Gr i k)‖ ≤ C' * (p : ℝ) ^ n) ∧
        (∀ i k, ‖constantCoeff (Gi i k)‖ ≤ C' * ((p : ℝ) ^ n)⁻¹)

def relationLinearTermBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S →
    gaussFieldComponentBound S → ∀ r : ℕ, ∃ C : ℝ, ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (g : Fin r → Fin S.h → ℤ_[p]) (s : Finset (padicRationalSpace p S.h))
      (φ : Fin r → padicRationalSpace p S.h → S.PS),
      (∀ i, ∀ a ∈ s, a ∈ S.lat n ∧ φ i a ∈ S.PolydiscTateAlgebra S.F') →
      ∑ i, (∑ a ∈ s, S.mono a (φ i a)) *
          (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • fun j => (g i j : ℚ_[p])) 1 - 1) = 0 →
      ∀ j, ‖∑ i, (∑ a ∈ s, constantCoeff (φ i a)) * S.ι (g i j)‖ ≤
        C * ((p : ℝ) ^ n)⁻¹ * ⨆ i, S.snorm (∑ a ∈ s, S.mono a (φ i a))

def basisMaxNorm {F K : Type*} [NormedField F] [AddCommGroup K] [Module F K] {m : ℕ}
    (b : Module.Basis (Fin m) F K) (v : K) : ℝ := ⨆ i, ‖b.repr v i‖

def basisMaxDist {F K : Type*} [NormedField F] [AddCommGroup K] [Module F K] {m : ℕ}
    (b : Module.Basis (Fin m) F K) (v : K) (U : Submodule F K) : ℝ :=
  ⨅ u : U, basisMaxNorm b (v - u)

structure basisSequenceBounds {F K : Type*} [NormedField F] [AddCommGroup K] [Module F K] {m qd : ℕ}
    (q : ℝ) (B : LinearMap.BilinForm F K) (Y : K →ₗ[F] (Fin qd → F)) (K1 : Submodule F K)
    (w : ℕ → Module.Basis (Fin m) F K) : Prop where
  C0 : ∃ C : ℝ, ∀ n : ℕ, (∀ v v', ‖B v v'‖ ≤ C * q ^ n * basisMaxNorm (w n) v * basisMaxNorm (w n) v') ∧
    ∀ v, v ≠ 0 → ∃ v', v' ≠ 0 ∧ basisMaxNorm (w n) v * basisMaxNorm (w n) v' ≤ C * (q ^ n)⁻¹ * ‖B v v'‖
  C1 : ∃ C : ℝ, ∀ n : ℕ, ∀ v, ‖Y v‖ ≤ C * basisMaxNorm (w n) v
  C2 : ∀ k ∈ K1, ∃ Ck : ℝ, ∀ n : ℕ, ∀ v, ‖B v k‖ ≤ Ck * basisMaxNorm (w n) v

def perfectFormBasisLemma : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (K : Type) [AddCommGroup K] [Module F K] (m qd : ℕ) (q : ℝ), 1 < q →
    ∀ (B : LinearMap.BilinForm F K) (Y : K →ₗ[F] (Fin qd → F)) (K1 : Submodule F K)
      (w : ℕ → Module.Basis (Fin m) F K),
      B.Nondegenerate → (∃ ε : F, (ε = 1 ∨ ε = -1) ∧ ∀ x y, B x y = ε * B y x) →
      (∀ x ∈ K1, ∀ y ∈ K1, B x y = 0) → (∀ x ∈ K1, Y x = 0) → basisSequenceBounds q B Y K1 w →
      (∀ v, (∀ x, x ∈ LinearMap.ker Y ⊓ B.orthogonal K1 → B x v = 0) →
          v ∈ LinearMap.ker Y ⊓ B.orthogonal K1) ∧
      ∀ (Joo : Submodule F K) (b0 : Module.Basis (Fin m) F K) (c : ℝ), 0 < c →
        Joo ≤ LinearMap.ker Y ⊓ B.orthogonal K1 → (∀ x ∈ Joo, ∀ y ∈ Joo, B x y = 0) →
        m ≤ 2 * Module.finrank F Joo →
        (∀ n : ℕ, ∀ v ∈ Joo, c * basisMaxDist b0 v K1 ≤ basisMaxNorm (w n) v) →
        ∀ v ∈ B.orthogonal K1, Y v = 0


section C3Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def realizesInCoordinates (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (N : leafBundle S L Y) (eqv : Fin N.B.n ≃ Fin (D.R + D.R)) : Prop :=
  N.H = D.H ∧ N.B.m = D.R ∧
    (∀ r ∈ admissibleNormRadii Cp p, N.B.e r = (AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockIdempotent Y.sF D.T C).submatrix eqv eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.na w = AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockConnection (⇑Y.ds) Y.sF D.T C C' (w ∘ eqv.symm) ∘ eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ σ : N.H, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.ρ σ w = AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockSemilinearAction (Y.act σ)
        (AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockCocycleMatrix (⇑Y.ds) (MvPowerSeries.C (AbsoluteGrothendieck.SenModuleBundle.Stmt.chiInvScalar S σ)) (D.U σ))
        (w ∘ eqv.symm) ∘ eqv)

def firstCoordinates {n R : ℕ} (eqv : Fin n ≃ Fin (R + R)) (v : Fin n → S.Ainf) : Fin R → S.Ainf :=
  fun i => v (eqv.symm (Fin.castAdd R i))

end C3Defs

def senProjectorBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∀ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
      (mx : Cp → ℕ), AbsoluteGrothendieck.SenOperatorRankOne.Stmt.leafClassDecomposition N XX E mx → ∀ C0 : ℝ, LeafDerivationBound S L Y C0 →
    ∃ Cb : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ x ∈ XX,
      ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
        vectorSpectralNorm S (firstCoordinates eqv (((E x (Y.rho n)).map (Y.jt n)).mulVec v)) ≤
          Cb * vectorSpectralNorm S (firstCoordinates eqv v)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
