import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RingOfIntegersStatement

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev WittVectorUnitBall (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] : Type :=
  WittVector p (ultrametricClosedUnitBallSubring E)

def inc (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] : WittVectorUnitBall p E →+* WittVector p E :=
  WittVector.map (ultrametricClosedUnitBallSubring E).subtype

structure Tilt (K : Type) [NontriviallyNormedField K] (E : Type) [NontriviallyNormedField E]
    [IsUltrametricDist E] where
  norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹
  sharp : E →* K
  sharp_norm : ∀ x : E, ‖sharp x‖ = ‖x‖
  sharp_surj : ∀ y : K, ∃ x : E, sharp x = y
  sharp_add : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖sharp (x + y) - sharp x - sharp y‖ ≤ (p : ℝ)⁻¹
  th : WittVectorUnitBall p E →+* K
  th_le : ∀ x : WittVectorUnitBall p E, ‖th x‖ ≤ 1
  th_onto : ∀ y : K, ‖y‖ ≤ 1 → ∃ x : WittVectorUnitBall p E, th x = y
  th_teich : ∀ x : ultrametricClosedUnitBallSubring E, th (WittVector.teichmuller p x) = sharp (x : E)
  eps : ℕ → ultrametricClosedUnitBallSubring E
  eps_pow : ∀ j : ℕ, eps (j + 1) ^ p = eps j
  eps_zero : sharp (eps 0 : E) = 1
  eps_one : sharp (eps 1 : E) ≠ 1
  th_ker : ∀ x : WittVectorUnitBall p E, th x = 0 →
    ∃ y : WittVectorUnitBall p E, x = (∑ i ∈ Finset.range p, WittVector.teichmuller p (eps 1) ^ i) * y

section

variable {p} {K : Type} [NontriviallyNormedField K] {E : Type} [NontriviallyNormedField E]
  [IsUltrametricDist E] {h g : ℕ}

def Tilt.thetaFrobeniusIterate (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) : K :=
  T.th ((WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[n] x)

def Tilt.mu (T : Tilt p K E) (j : ℕ) : WittVector p E :=
  inc p E (WittVector.teichmuller p (T.eps j) - 1)

def Tilt.MemThetaFiltration (T : Tilt p K E) (LL : Submodule K (Fin h → K)) (j : ℕ) (y : Fin h → WittVectorUnitBall p E) : Prop :=
  ∀ n : ℕ, n < j → (fun l : Fin h => T.thetaFrobeniusIterate n (y l)) ∈ LL

def Tilt.IsThetaFiltrationGenerator (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)) : Prop :=
  G 0 = 1 ∧ (∀ j : ℕ, G j * Gi j = 1) ∧
    ∀ (j : ℕ) (x : Fin h → WittVector p E),
      (∀ (l : Fin h) (n : ℕ), ‖(((Gi j).mulVec x) l).coeff n‖ ≤ 1) ↔
        ∃ y : Fin h → WittVectorUnitBall p E, (∀ l : Fin h, x l = inc p E (y l)) ∧ T.MemThetaFiltration LL j y

def Tilt.IsFr (T : Tilt p K E) (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E))
    (f fi : Matrix (Fin h) (Fin h) (WittVector p E)) : Prop :=
  f * fi = 1 ∧ (∀ j : ℕ, HasIntegralWittEntries p (Gi j * f) ∧ HasIntegralWittEntries p (T.mu j • (fi * G j))) ∧
    HasIntegralWittEntries p (fi * f.map WittVector.frobenius)

def Osp (v : Fin g → Fin h → K) (w : Fin h → K) : Prop :=
  ∃ o : Fin g → K, (∀ k : Fin g, ‖o k‖ ≤ 1) ∧ w = ∑ k : Fin g, o k • v k

def Tilt.Big (T : Tilt p K E) (v : Fin g → Fin h → K) : Prop :=
  ∀ (j : ℕ) (y : Fin h → WittVectorUnitBall p E), T.MemThetaFiltration (Submodule.span K (Set.range v)) j y →
    Osp v (fun l : Fin h => (T.sharp (T.eps j : E) - 1) * T.th (y l))

def HasIntegralCoeffs₄ (f : PowerSeries K) : Prop := ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1

variable (p) in
def lg (c : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun m : ℕ =>
    if m = p ^ Nat.log p m then c (Nat.log p m) / (p : K) ^ Nat.log p m else 0

def ex1 [CharZero K] (y : PowerSeries K) : PowerSeries K := (PowerSeries.exp K).subst y

def B5 [CharZero K] (v : Fin g → Fin h → K) : Prop :=
  ∀ (c : Fin h → PowerSeries K) (n : ℕ), 1 ≤ n →
    (∀ m : ℕ, (fun l : Fin h => PowerSeries.coeff m (c l)) ∈ Submodule.span K (Set.range v)) →
    (∀ m : ℕ, m < n → ∀ l : Fin h, PowerSeries.coeff m (c l) = 0) →
    (∀ l : Fin h, HasIntegralCoeffs₄ (ex1 (c l))) →
    Osp v (fun l : Fin h => PowerSeries.coeff n (c l))

variable (p) in
def HasLogCoeffVectors [CharZero K] (b : Fin g → Fin h → K) : Prop :=
  ∃ c : Fin g → ℕ → Fin h → K, LinearIndependent K (fun i : Fin g => c i 0) ∧
    Submodule.span K (Set.range fun i : Fin g => c i 0) = Submodule.span K (Set.range b) ∧
    (∀ (i : Fin g) (n : ℕ), Osp (fun k : Fin g => c k 0) (c i n)) ∧
    (∀ (i : Fin g) (l : Fin h), HasIntegralCoeffs₄ (ex1 (lg p fun n : ℕ => c i n l))) ∧
    B5 (fun k : Fin g => c k 0)

end

def TiltExistence : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K], ‖(p : K)‖ = (p : ℝ)⁻¹ →
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : CharP E p) (_ : PerfectRing E p), Nonempty (Tilt p K E)

def TiltIsAlgClosed : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [CharP E p] [PerfectRing E p], Tilt p K E → IsAlgClosed E

def TiltModulesFree : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (T : Tilt p K E) (h : ℕ) (LL : Submodule K (Fin h → K)),
    ∃ G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E), T.IsThetaFiltrationGenerator LL G Gi

def TiltFrameExistence : Prop :=
  FrameExistence p →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (T : Tilt p K E) (h : ℕ) (LL : Submodule K (Fin h → K))
    (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)), T.IsThetaFiltrationGenerator LL G Gi →
    ∃ f fi : Matrix (Fin h) (Fin h) (WittVector p E), T.IsFr G Gi f fi

def LatticeStatement : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (T : Tilt p K E) (h g : ℕ) (b : Fin g → Fin h → K)
    (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E))
    (f fi : Matrix (Fin h) (Fin h) (WittVector p E)), LinearIndependent K b →
    T.IsThetaFiltrationGenerator (Submodule.span K (Set.range b)) G Gi → T.IsFr G Gi f fi →
    ∃ x : Fin g → Fin h → WittVectorUnitBall p E,
      LinearIndependent K (fun (i : Fin g) (l : Fin h) => T.th (x i l)) ∧
      Submodule.span K (Set.range fun (i : Fin g) (l : Fin h) => T.th (x i l)) =
        Submodule.span K (Set.range b) ∧
      (∀ (i : Fin g) (n : ℕ), Osp (fun (k : Fin g) (l : Fin h) => T.th (x k l))
        (fun l : Fin h => T.thetaFrobeniusIterate n (x i l))) ∧
      T.Big (fun (k : Fin g) (l : Fin h) => T.th (x k l))

def ArtinHasseIntegrality : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K],
    ‖(p : K)‖ = (p : ℝ)⁻¹ → HasIntegralCoeffs₄ (ex1 (lg p fun _ : ℕ => (1 : K)))

def ArtinHasseCurveStep : Prop :=
  ArtinHasseIntegrality p →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (T : Tilt p K E) (x : WittVectorUnitBall p E),
    HasIntegralCoeffs₄ (ex1 (lg p fun n : ℕ => T.thetaFrobeniusIterate n x))

def ConsequenceOfArtinHasseIntegrality : Prop :=
  ArtinHasseIntegrality p →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (T : Tilt p K E) (h g : ℕ) (v : Fin g → Fin h → K),
    LinearIndependent K v → T.Big v → B5 v

def LogCoeffVectorsExistence : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (h g : ℕ) (b : Fin g → Fin h → K), ‖(p : K)‖ = (p : ℝ)⁻¹ →
    LinearIndependent K b → HasLogCoeffVectors p b

def CurveOfCoeffVectors : Prop := LogCoeffVectorsExistence p → CurveLogarithmExistence p

end

end AbsoluteGrothendieck.TiltCurvesLeaf
