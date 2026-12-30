import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle

namespace AbsoluteGrothendieck.SenModuleBundle.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

section Alg

variable {A : Type*} [CommRing A] {R : ℕ}

def senQuadraticRelation (s : A) (T C : Matrix (Fin R) (Fin R) A) : Prop := (1 - T) * T = s • C

def senDerivativeRelation (s : A) (d : A → A) (T C C' : Matrix (Fin R) (Fin R) A) : Prop :=
  (1 - T) * (T.map d - C) = s • C'

def senBlockIdempotent (s : A) (T C : Matrix (Fin R) (Fin R) A) : Matrix (Fin (R + R)) (Fin (R + R)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T (s • 1) C (1 - T))

def senConnectionMatrix (d : A → A) (T C C' : Matrix (Fin R) (Fin R) A) : Matrix (Fin (R + R)) (Fin (R + R)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (T.map d - C) T C' C)

def senBlockConnection (d : A → A) (s : A) (T C C' : Matrix (Fin R) (Fin R) A) (w : Fin (R + R) → A) :
    Fin (R + R) → A :=
  (senBlockIdempotent s T C).mulVec (fun i => d (w i)) + (senConnectionMatrix d T C C').mulVec w

def senBlockCocycleMatrix (d : A → A) (c : A) (U : Matrix (Fin R) (Fin R) A) : Matrix (Fin (R + R)) (Fin (R + R)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (c • U) 0 (c • U.map d) U)

def senBlockSemilinearAction (act : A → A) (Ut : Matrix (Fin (R + R)) (Fin (R + R)) A) (w : Fin (R + R) → A) :
    Fin (R + R) → A :=
  Ut.mulVec (fun i => act (w i))

end Alg

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def taylorExpansionOfRep (S : W4Base p Cp G) (χ : AddChar (padicRationalSpace p S.h) Cp)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : S.PS :=
  y.coeff.sum fun a f => MvPowerSeries.C (χ a) * S.expLin (S.lin a) * f

def taylorExpansionAtChar (S : W4Base p Cp G) (χ : AddChar (padicRationalSpace p S.h) Cp) (x : S.Ainf) : S.PS :=
  taylorExpansionOfRep S χ (Quot.out x)

def chiInvScalar (S : W4Base p Cp G) (σ : G) : Cp := S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

structure senModuleData (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) where
  R : ℕ
  H : Subgroup G
  H_open : IsOpen (H : Set G)
  T : Matrix (Fin R) (Fin R) S.PS
  T_mem : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, T i j ∈ tateAlgebraEqualRadius Cp S.g r
  U : G → Matrix (Fin R) (Fin R) S.PS
  U_int : ∀ σ ∈ H, ∀ i j, U σ i j ∈ S.integralPowerSeries
  U_one : U 1 = 1
  U_mul : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (Y.act σ)
  U_cont : ∀ r ∈ admissibleNormRadii Cp p, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in nhds (1 : G), σ ∈ H →
    ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r) (U σ i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j) ≤ ε
  U_sen : ∀ σ ∈ H, U σ * T.map (Y.act σ) = (U σ).map (fun f => Y.sF * Y.ds f) + T * U σ
  n1 : ℕ
  n1_le : L.n0 ≤ n1
  c : ℝ
  T_bound : ∀ n, n1 ≤ n → ∀ i j, S.snorm (Y.jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)
  J : ∀ n, n1 ≤ n → ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
    ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
      g.map S.E + T.map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
        g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)
  C0 : ℝ
  dA_snorm_le : ∀ n, n1 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (Y.dA n x) ≤ C0 * S.snorm x

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

abbrev senDataIdempotent (D : senModuleData S L Y) (C : Matrix (Fin D.R) (Fin D.R) S.PS) :
    Matrix (Fin (D.R + D.R)) (Fin (D.R + D.R)) S.PS :=
  senBlockIdempotent Y.sF D.T C

def leafBundleRealizesSenData (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (N : leafBundle S L Y) : Prop :=
  N.H = D.H ∧ N.B.m = D.R ∧ ∃ eqv : Fin N.B.n ≃ Fin (D.R + D.R),
    (∀ r ∈ admissibleNormRadii Cp p, N.B.e r = (senBlockIdempotent Y.sF D.T C).submatrix eqv eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.na w = senBlockConnection (⇑Y.ds) Y.sF D.T C C' (w ∘ eqv.symm) ∘ eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ σ : N.H, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.ρ σ w = senBlockSemilinearAction (Y.act σ)
        (senBlockCocycleMatrix (⇑Y.ds) (MvPowerSeries.C (chiInvScalar S σ)) (D.U σ)) (w ∘ eqv.symm) ∘ eqv)

end

end AbsoluteGrothendieck.SenModuleBundle.Stmt
