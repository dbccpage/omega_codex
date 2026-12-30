import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
abbrev GC (N : ℕ) := GL (Fin N) ℂ
abbrev SymmetricComplexGL (N : ℕ) := complexGLSymmetricSpace N
abbrev CochainIndex (N : ℕ) (δ : Type) := Finset (Sy.ιP N) × δ
abbrev CochainMatrix (N : ℕ) (δ : Type) := Matrix (CochainIndex N δ) (CochainIndex N δ) ℂ
def entrywiseLeftDeriv {X Y : Type} (Z : (SymmetricComplexGL N).g) (k : GC N → Matrix X Y ℂ) (x : GC N) : Matrix X Y ℂ :=
  of fun P Q => deriv (fun t => k ((SymmetricComplexGL N).ex Z t * x) P Q) 0
def dRm {X Y : Type} (Z : (SymmetricComplexGL N).g) (k : GC N → Matrix X Y ℂ) (x : GC N) : Matrix X Y ℂ :=
  of fun P Q => deriv (fun t => k (x * (SymmetricComplexGL N).ex Z t) P Q) 0
section ker
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def e1 (i : Sy.ιP N) : CochainMatrix N δ := eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)
def eW (i : Sy.ιP N) : CochainMatrix N δ := eps ℂ i ⊗ₖ w.dW ((SymmetricComplexGL N).Y i)
def kA (g : GC N) : CochainMatrix N δ := (Lam ((SymmetricComplexGL N).adp g)).map Complex.ofReal ⊗ₖ w.W g
def sI : CochainMatrix N δ := (exteriorParityMatrix ℂ * Lam (((SymmetricComplexGL N).s : ℂ) • (1 : Matrix (Sy.ιP N) (Sy.ιP N) ℂ))) ⊗ₖ w.I
def SmK {X Y : Type} (k : GC N → Matrix X Y ℂ) : Prop := ∀ P Q x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ,
  ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, k y P Q = F (y : Matrix (Fin N) (Fin N) ℂ)
structure Ker (k : GC N → CochainMatrix N δ) : Prop where
  sm : SmK k
  cs : HasCompactSupport k
  eqL : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k (g * x) = kA w g * k x
  eqR : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k (x * g) = k x * kA w g
def dK (e : ℕ) (k : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := ∑ i,
  ((-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k x) + eW w i * k x) - (-1 : ℂ) ^ e • (-(dRm ((SymmetricComplexGL N).Y i) k x * e1 i) + k x * eW w i))
def Deg0 (k : GC N → CochainMatrix N δ) : Prop := ∀ x P Q, k x P Q ≠ 0 → Q.1.card = P.1.card
def Chain (k : GC N → CochainMatrix N δ) : Prop := Ker w k ∧ Deg0 k ∧ ∀ x, dK w 0 k x = 0
def LowersDegreeByOne (h : GC N → CochainMatrix N δ) : Prop := ∀ x P Q, h x P Q ≠ 0 → Q.1.card = P.1.card + 1
def fk (k : GC N → CochainMatrix N δ) (x : GC N) : ℂ := (sI w * k x).trace
def twC (Y : (SymmetricComplexGL N).g) (φ : GC N → ℂ) (x : GC N) : ℂ := deriv (fun t => φ ((SymmetricComplexGL N).ex Y t * x * (SymmetricComplexGL N).ex Y t)) 0
def NullHomotopicTwistedDivergence : Prop := ∀ (h : GC N → CochainMatrix N δ), Ker w h → LowersDegreeByOne h → ∀ x,
  fk w (dK w 1 h) x = -∑ i, twC ((SymmetricComplexGL N).Y i) (fun y => (sI w * (e1 i * h y)).trace) x
end ker
def rvE : GC N ≃* GC N := Units.mapEquiv (reindexAlgEquiv ℂ ℂ (Fin.revPerm : Equiv.Perm (Fin N))).toMulEquiv
def thJ (x : GC N) : GC N := rvE ((SymmetricComplexGL N).θ x)
def AntidiagonalPermGL (N : ℕ) : GC N := GeneralLinearGroup.mkOfDetNeZero ((Fin.revPerm : Equiv.Perm (Fin N)).permMatrix ℂ)
  (by rw [det_permutation]; simp)
def bk (I : Finset ℕ) (a : Fin N) : ℕ := (I.filter (· ≤ (a : ℕ))).card
def IsThetaStableBreakSet (N : ℕ) (I : Finset ℕ) : Prop := (∀ i ∈ I, 0 < i ∧ i < N) ∧ ∀ i ∈ I, N - i ∈ I
def inQ (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : Prop := ∀ a b, bk I b < bk I a → x a b = 0
def inM (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : Prop := ∀ a b, bk I a ≠ bk I b → x a b = 0
abbrev Pn (N : ℕ) (I : Finset ℕ) := {p : Fin N × Fin N // bk I p.1 < bk I p.2}
def nU (I : Finset ℕ) (u : Pn N I → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + of fun a b => if h : bk I a < bk I b then u ⟨(a, b), h⟩ else 0
def fM (f : GC N → ℂ) (X : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if h : X.det ≠ 0 then f (GeneralLinearGroup.mkOfDetNeZero X h) else 0
def cT (I : Finset ℕ) (f : GC N → ℂ) (m : GC N) : ℂ := ∫ u, fM f ((m : Matrix (Fin N) (Fin N) ℂ) * nU I u)
def bTr (I : Finset ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) (c : ℕ) : ℂ := ∑ a ∈ Finset.univ.filter (fun a => bk I a = c), Y a a
def IsHermitianBlockOrthogonal (I : Finset ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) : Prop := Yᴴ = Y ∧ inM I Y ∧ ∀ c ≤ I.card, bTr I Y c = bTr I Y (I.card - c)
def twJ (Y : (SymmetricComplexGL N).g) (φ : GC N → ℂ) (m : GC N) : ℂ := deriv (fun t => φ ((thJ ((SymmetricComplexGL N).ex Y t))⁻¹ * m * (SymmetricComplexGL N).ex Y t)) 0
def dv (ψ : GC N → Matrix (Fin N) (Fin N) ℂ) (m : GC N) : ℂ :=
  ∑ i, twJ ((SymmetricComplexGL N).Y i) (fun y => (((SymmetricComplexGL N).Y i).1 * ψ y).trace) m
def memExpEntryBall (R : ℝ) (y : GC N) : Prop := ∀ a b, ‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ Real.exp R ∧
  ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ Real.exp R
def bZ (a : Sy.ιP N ⊕ Sy.ιK N) : (SymmetricComplexGL N).g := Sum.elim (SymmetricComplexGL N).Y (SymmetricComplexGL N).X a
def dRw : List (Sy.ιP N ⊕ Sy.ιK N) → (GC N → ℂ) → GC N → ℂ
  | [] , φ => φ
  | a :: l, φ => rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) (dRw l φ)
def DerivativeSupNorm (r : ℕ) (φ : GC N → ℂ) : ℝ := ⨆ (l : List (Sy.ιP N ⊕ Sy.ιK N)) (_ : l.length ≤ r) (x : GC N), ‖dRw l φ x‖
def CnK {X Y : Type} (r : ℕ) (k : GC N → Matrix X Y ℂ) : ℝ := ⨆ (P : X) (Q : Y), DerivativeSupNorm r fun x => k x P Q
structure Fld (I : Finset ℕ) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (r : ℕ) (B : ℝ) : Prop where
  sm : SmK ψ
  val : ∀ y : GC N, ∃ A A', IsHermitianBlockOrthogonal I A ∧ IsHermitianBlockOrthogonal I A' ∧ ψ y = A + Complex.I • A'
  eqv : ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, ψ ((thJ g)⁻¹ * y * g) = ((g⁻¹ : GC N) : Matrix _ _ ℂ) * ψ y * (g : Matrix (Fin N) (Fin N) ℂ)
  supp : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → ψ y ≠ 0 → memExpEntryBall R y
  bd : CnK r ψ ≤ B
def LocLem : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ), IsThetaStableBreakSet N I → I.Nonempty →
  ∀ r : ℕ, ∃ C : ℝ, ∀ (R : ℝ) (k : GC N → CochainMatrix N δ), 1 ≤ R → Chain w k → (∀ y, k y ≠ 0 → memExpEntryBall R y) →
    ∃ ψ, Fld I ψ (C * R) r (C * Real.exp (C * R) * CnK r k) ∧
      ∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → cT I (fun y => fk w k (AntidiagonalPermGL N * y)) m = dv ψ m
def NullHomotopicDivergenceLocalForm : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (r : ℕ), ∃ C : ℝ, ∀ (R : ℝ)
  (h : GC N → CochainMatrix N δ), 1 ≤ R → Ker w h → LowersDegreeByOne h → (∀ y, h y ≠ 0 → memExpEntryBall R y) →
    ∃ ψ, Fld ∅ ψ (C * R) r (C * Real.exp (C * R) * CnK r h) ∧ ∀ m : GC N, fk w (dK w 1 h) (AntidiagonalPermGL N * m) = dv ψ m
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
abbrev CH (π : UnitaryContinuousRep (GC N)) (δ : Type) [Fintype δ] := PiLp 2 (fun _ : CochainIndex N δ => π.E)
def CoK (π : UnitaryContinuousRep (GC N)) : Submodule ℂ (CH π δ) where
  carrier := {c | ∀ g ∈ (SymmetricComplexGL N).K, ∀ p, ∑ q, kA w g p q • π.ρ g (c q) = c p}
  add_mem' {a b} ha hb g hg p := by
    simp only [Set.mem_setOf_eq] at *
    simp only [PiLp.add_apply, map_add, smul_add, Finset.sum_add_distrib, ha g hg p, hb g hg p]
  zero_mem' g hg p := by simp
  smul_mem' z a ha g hg p := by
    simp only [Set.mem_setOf_eq] at *
    simp only [PiLp.smul_apply, map_smul, smul_comm _ z, ← Finset.smul_sum, ha g hg p]
def opF (μ : Measure (GC N)) (π : UnitaryContinuousRep (GC N)) (k : GC N → CochainMatrix N δ) (c : CH π δ) : CH π δ :=
  (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q, k x p q • π.ρ x (c q) ∂μ
def kernelConvolution₂ (μ : Measure (GC N)) (k₁ k₂ : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := of fun P Q => ∫ y, (k₁ y * k₂ (y⁻¹ * x)) P Q ∂μ
def SmC (π : UnitaryContinuousRep (GC N)) (c : CH π δ) : Prop := ∀ p, (SymmetricComplexGL N).SmV π (c p)
def Lap (π : UnitaryContinuousRep (GC N)) (c : CH π δ) : CH π δ := (WithLp.equiv 2 _).symm fun p =>
  (w.cas : ℂ) • c p - (∑ i, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c p)) -
    ∑ a, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (c p)))
structure ResOf (μ : Measure (GC N)) (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ) : Prop where
  sa : IsSelfAdjoint R
  nonneg : ∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ
  le_one : ‖R‖ ≤ 1
  inv : ∀ c ∈ CoK w π, R c ∈ CoK w π
  perp : ∀ c, (∀ c' ∈ CoK w π, ⟪c', c⟫_ℂ = 0) → R c = 0
  res : ∀ c ∈ CoK w π, SmC π c → R (c + Lap w π c) = c
  comm : ∀ k, Ker w k → ∀ c ∈ CoK w π, R (opF μ π k c) = opF μ π k (R c)
  dn : ∀ m : ℕ, ∀ v ∈ CoK w π, (∀ c ∈ CoK w π, (∀ j ≤ m, SmC π ((fun x => x + Lap w π x)^[j] c)) →
    ⟪v, (fun x => x + Lap w π x)^[m] c⟫_ℂ = 0) → v = 0
def Res : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ π : UnitaryContinuousRep (GC N), ∃ R, ResOf w μ π R
def SOp : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ c : ℝ, 0 < c → ∃ (S : GC N → CochainMatrix N δ) (η : ℝ), 0 < η ∧ Chain w S ∧
    (∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ S A x - A x = dK w 1 h x) ∧
    ∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), ResOf w μ π R → ∀ x ∈ CoK w π,
      ‖opF μ π S x‖ ≤ ‖x‖ ∧ (∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ‖opF μ π S (cfc g R x)‖ ≤ (1 - η) * ‖cfc g R x‖) ∧ (R x = x → opF μ π S x = x)
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
def tW {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (Φ : GC N → Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ)
    (x : GC N) : CochainMatrix N δ := (Φ x).map Complex.ofReal ⊗ₖ w.W x
def L1K {δ : Type} [Fintype δ] (μ : Measure (GC N)) (k : GC N → CochainMatrix N δ) : ℝ := ∑ P, ∑ Q, ∫ x, ‖k x P Q‖ ∂μ
def ChainMapKernelAlgebra : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  (∀ Φ, EulerPoincareKernel (SymmetricComplexGL N) μ Φ → Chain w (tW w Φ) ∧ ∀ x, fk w (tW w Φ) x = w.φ Φ x) ∧
  (∀ A B, Chain w A → Chain w B → Chain w (kernelConvolution₂ μ A B)) ∧
  (∀ A h, Chain w A → Ker w h → LowersDegreeByOne h → Ker w (kernelConvolution₂ μ A h) ∧ LowersDegreeByOne (kernelConvolution₂ μ A h) ∧ Ker w (kernelConvolution₂ μ h A) ∧
    LowersDegreeByOne (kernelConvolution₂ μ h A) ∧ (∀ x, kernelConvolution₂ μ A (dK w 1 h) x = dK w 1 (kernelConvolution₂ μ A h) x) ∧
    ∀ x, kernelConvolution₂ μ (dK w 1 h) A x = dK w 1 (kernelConvolution₂ μ h A) x) ∧
  (∀ A B C, Ker w A → Ker w B → Ker w C → kernelConvolution₂ μ (kernelConvolution₂ μ A B) C = kernelConvolution₂ μ A (kernelConvolution₂ μ B C)) ∧
  (∀ A B (π : UnitaryContinuousRep (GC N)) (c : CH π δ), Ker w A → Ker w B → opF μ π (kernelConvolution₂ μ A B) c = opF μ π A (opF μ π B c)) ∧
  (∀ A B R R', Ker w A → Ker w B → (∀ y, A y ≠ 0 → memExpEntryBall R y) → (∀ y, B y ≠ 0 → memExpEntryBall R' y) →
    ∀ y, kernelConvolution₂ μ A B y ≠ 0 → memExpEntryBall (R + R' + Real.log N + 1) y) ∧
  (∀ A B (r : ℕ), Ker w A → Ker w B → CnK r (kernelConvolution₂ μ A B) ≤ L1K μ A * CnK r B) ∧
  ∀ A (π : UnitaryContinuousRep (GC N)) (c : CH π δ), Ker w A → ‖opF μ π A c‖ ≤ L1K μ A * ‖c‖
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
def cpow {δ : Type} [Fintype δ] [DecidableEq δ] (μ : Measure (GC N)) (A B : GC N → CochainMatrix N δ) : ℕ → GC N → CochainMatrix N δ
  | 0 => B
  | m + 1 => kernelConvolution₂ μ A (cpow μ A B m)
def L1Conv : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  (∀ A B, Ker w A → Ker w B → L1K μ (kernelConvolution₂ μ A B) ≤ L1K μ A * L1K μ B) ∧
  ∀ (S B : GC N → CochainMatrix N δ) (R R' : ℝ) (r : ℕ), Ker w S → Ker w B → 0 ≤ R → 0 ≤ R' →
    (∀ y, S y ≠ 0 → memExpEntryBall R y) → (∀ y, B y ≠ 0 → memExpEntryBall R' y) → ∀ m : ℕ,
    Ker w (cpow μ S B m) ∧ (Chain w S → Chain w B → Chain w (cpow μ S B m)) ∧
    (∀ y, cpow μ S B m y ≠ 0 → memExpEntryBall (m * (R + Real.log N + 1) + R') y) ∧
    L1K μ (cpow μ S B m) ≤ L1K μ S ^ m * L1K μ B ∧ CnK r (cpow μ S B m) ≤ L1K μ S ^ m * CnK r B
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
def IsHomotopicToOne {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) (B : GC N → CochainMatrix N δ) : Prop :=
  Chain w B ∧ ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ B A x - A x = dK w 1 h x
def EulerPoincareHomotopy : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  (∀ V : Set (GC N), IsOpen V → ((SymmetricComplexGL N).K : Set (GC N)) ⊆ V → ∃ Φ, EulerPoincareKernel (SymmetricComplexGL N) μ Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ IsHomotopicToOne w μ (tW w Φ) ∧
    ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ A (tW w Φ) x - A x = dK w 1 h x) ∧
  (∀ Φ₁ Φ₂, EulerPoincareKernel (SymmetricComplexGL N) μ Φ₁ → EulerPoincareKernel (SymmetricComplexGL N) μ Φ₂ →
    kernelConvolution₂ μ (tW w Φ₁) (tW w Φ₂) = tW w (fun x => of fun P Q => ∫ y, (Φ₁ (x * y) * Φ₂ y⁻¹) P Q ∂μ)) ∧
  (∀ S A (j : ℕ), IsHomotopicToOne w μ S → Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧
    ∀ x, ((fun A' => kernelConvolution₂ μ S A')^[j] A) x - A x = dK w 1 h x)
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
variable {N : ℕ}
abbrev Mx (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
section masks
variable (I : Finset ℕ)
def mM (Y : Mx N) : Mx N := of fun a b => if bk I a = bk I b then Y a b else 0
def mU (Y : Mx N) : Mx N := of fun a b => if bk I a < bk I b then Y a b else 0
def strictBlockLowerPart (Y : Mx N) : Mx N := of fun a b => if bk I b < bk I a then Y a b else 0
def CompactPart (Y : Mx N) : Mx N := strictBlockLowerPart I Y - mU I Y
def ParabolicPart (Y : Mx N) : Mx N := mM I Y + (2 : ℂ) • mU I Y
theorem split (Y : Mx N) : mM I Y + mU I Y + strictBlockLowerPart I Y = Y := by
  ext a b
  simp only [mM, mU, strictBlockLowerPart, Matrix.add_apply, of_apply]
  rcases lt_trichotomy (bk I a) (bk I b) with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]
theorem Zo_add_Xo (Y : Mx N) : ParabolicPart I Y + CompactPart I Y = Y := by
  conv_rhs => rw [← split I Y]
  simp only [ParabolicPart, CompactPart, two_smul]; abel
theorem mU_H (Y : Mx N) : (mU I Y)ᴴ = strictBlockLowerPart I Yᴴ := by
  ext a b; simp only [mU, strictBlockLowerPart, conjTranspose_apply, of_apply]; split_ifs <;> simp
theorem conjTranspose_mD (Y : Mx N) : (strictBlockLowerPart I Y)ᴴ = mU I Yᴴ := by
  ext a b; simp only [mU, strictBlockLowerPart, conjTranspose_apply, of_apply]; split_ifs <;> simp
theorem conjTranspose_mM (Y : Mx N) : (mM I Y)ᴴ = mM I Yᴴ := by
  ext a b; simp only [mM, conjTranspose_apply, of_apply, eq_comm (a := bk I a)]; split_ifs <;> simp
theorem Xo_skewHermitian {Y : Mx N} (h : Yᴴ = Y) : (CompactPart I Y)ᴴ = -CompactPart I Y := by
  simp only [CompactPart, conjTranspose_sub, mU_H, conjTranspose_mD, h]; abel
theorem Xo_map_add (Y V : Mx N) : CompactPart I (Y + V) = CompactPart I Y + CompactPart I V := by
  ext a b; simp only [CompactPart, mU, strictBlockLowerPart, Matrix.add_apply, Matrix.sub_apply, of_apply]; split_ifs <;> first | ring | simp
theorem Xo_map_smul (c : ℂ) (Y : Mx N) : CompactPart I (c • Y) = c • CompactPart I Y := by
  ext a b; simp only [CompactPart, mU, strictBlockLowerPart, Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]; split_ifs <;> first | ring | simp
theorem Zo_map_add (Y V : Mx N) : ParabolicPart I (Y + V) = ParabolicPart I Y + ParabolicPart I V := by
  ext a b; simp only [ParabolicPart, mU, mM, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; split_ifs <;> first | ring | simp
theorem Zo_map_smul (c : ℂ) (Y : Mx N) : ParabolicPart I (c • Y) = c • ParabolicPart I Y := by
  ext a b; simp only [ParabolicPart, mU, mM, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; split_ifs <;> first | ring | simp
def memParabolicAlgebra (W : Mx N) : Prop := ∀ a b, bk I b < bk I a → W a b = 0
theorem qQ_Zo_holds (Y : Mx N) : memParabolicAlgebra I (ParabolicPart I Y) := fun a b h => by
  simp [ParabolicPart, mU, mM, h.ne', h.not_gt]
theorem parabolicAlgebra_mul {A B : Mx N} (hA : memParabolicAlgebra I A) (hB : memParabolicAlgebra I B) : memParabolicAlgebra I (A * B) := fun a b h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (bk I c) (bk I a) with h1 | h1
  · rw [hA a c h1, zero_mul]
  · rw [hB c b (lt_of_lt_of_le h h1), mul_zero]
theorem parabolicAlgebra_sub {A B : Mx N} (hA : memParabolicAlgebra I A) (hB : memParabolicAlgebra I B) : memParabolicAlgebra I (A - B) := fun a b h => by
  have := hA a b h; have := hB a b h; simp_all [Matrix.sub_apply]
def pp (W : Mx N) : Mx N := (2⁻¹ : ℂ) • (W + Wᴴ)
theorem pp_eq_self_of_hermitian {U : Mx N} (h : Uᴴ = U) : pp U = U := by
  simp only [pp, h, ← two_smul ℂ U, smul_smul]; norm_num
theorem pp_eq_zero_of_skewHermitian {U : Mx N} (h : Uᴴ = -U) : pp U = 0 := by simp [pp, h]
theorem cartanProjection_add (A B : Mx N) : pp (A + B) = pp A + pp B := by
  simp only [pp, conjTranspose_add, ← smul_add]; congr 1; abel
theorem isHermitianBlockOrthogonal_neg (A : Mx N) : pp (-A) = -pp A := by
  simp only [pp, conjTranspose_neg, ← smul_neg]; congr 1; abel
theorem isHermitianBlockOrthogonal_neg' (A : Mx N) : pp (-A) = -pp A := isHermitianBlockOrthogonal_neg A
theorem pp_Zo_of_hermitian {U : Mx N} (h : Uᴴ = U) : pp (ParabolicPart I U) = U := by
  have e : ParabolicPart I U = U - CompactPart I U := eq_sub_of_add_eq (Zo_add_Xo I U)
  rw [e, sub_eq_add_neg, cartanProjection_add, isHermitianBlockOrthogonal_neg, pp_eq_self_of_hermitian h, pp_eq_zero_of_skewHermitian (Xo_skewHermitian I h)]; simp
def Br (Y V : Mx N) : Mx N := (CompactPart I V * Y - Y * CompactPart I V) - (CompactPart I Y * V - V * CompactPart I Y)
theorem pp_commutator_Zo_eq_Br {Y V : Mx N} (hY : Yᴴ = Y) (hV : Vᴴ = V) : pp (ParabolicPart I Y * ParabolicPart I V - ParabolicPart I V * ParabolicPart I Y) = Br I Y V := by
  have eY : ParabolicPart I Y = Y - CompactPart I Y := eq_sub_of_add_eq (Zo_add_Xo I Y)
  have eV : ParabolicPart I V = V - CompactPart I V := eq_sub_of_add_eq (Zo_add_Xo I V)
  have sY := Xo_skewHermitian I hY
  have sV := Xo_skewHermitian I hV
  have e1 : pp (Y * V - V * Y) = 0 := pp_eq_zero_of_skewHermitian (by simp [conjTranspose_mul, hY, hV])
  have e2 : pp (CompactPart I Y * CompactPart I V - CompactPart I V * CompactPart I Y) = 0 := pp_eq_zero_of_skewHermitian (by simp [conjTranspose_mul, sY, sV])
  have e3 : pp (CompactPart I V * Y - Y * CompactPart I V) = CompactPart I V * Y - Y * CompactPart I V := pp_eq_self_of_hermitian (by simp [conjTranspose_mul, hY, sV]; abel)
  have e4 : pp (CompactPart I Y * V - V * CompactPart I Y) = CompactPart I Y * V - V * CompactPart I Y := pp_eq_self_of_hermitian (by simp [conjTranspose_mul, hV, sY]; abel)
  have : ParabolicPart I Y * ParabolicPart I V - ParabolicPart I V * ParabolicPart I Y = (Y * V - V * Y) + (CompactPart I Y * CompactPart I V - CompactPart I V * CompactPart I Y) +
      (CompactPart I V * Y - Y * CompactPart I V) + -(CompactPart I Y * V - V * CompactPart I Y) := by
    rw [eY, eV]; noncomm_ring
  rw [this, cartanProjection_add, cartanProjection_add, cartanProjection_add, isHermitianBlockOrthogonal_neg, e1, e2, e3, e4, Br]; abel
end masks
section cm
variable (I : Finset ℕ) (d : Fin N → ℝ)
def cm (Y : Mx N) : Mx N := of fun a b => ((d a : ℂ) - d b) * Y a b
def Tm (Y : Mx N) : Mx N := cm d (CompactPart I Y)
theorem cm_eq (Y : Mx N) : cm d Y = diagonal (fun a => (d a : ℂ)) * Y - Y * diagonal (fun a => (d a : ℂ)) := by
  ext a b; simp [cm, Matrix.sub_apply, mul_comm]; ring
theorem cm_add (Y V : Mx N) : cm d (Y + V) = cm d Y + cm d V := by
  ext a b; simp [cm, Matrix.add_apply, mul_add]
theorem cm_neg (Y : Mx N) : cm d (-Y) = -cm d Y := by
  ext a b; simp [cm]
theorem cm_sub (Y V : Mx N) : cm d (Y - V) = cm d Y - cm d V := by
  ext a b; simp [cm, Matrix.sub_apply, mul_sub]
theorem cm_comm (A B : Mx N) : cm d (A * B - B * A) = (cm d A * B - B * cm d A) + (A * cm d B - cm d B * A) := by
  simp only [cm_eq]; noncomm_ring
theorem cm_H (Y : Mx N) : (cm d Y)ᴴ = -cm d Yᴴ := by
  ext a b; simp [cm, conjTranspose_apply]; ring
variable (hd : ∀ a b, bk I a = bk I b → d a = d b)
include hd
theorem commutator_leviPart_eq_zero (Y : Mx N) : cm d (mM I Y) = 0 := by
  ext a b; simp only [cm, mM, of_apply, Matrix.zero_apply]
  split_ifs with h
  · simp [hd a b h]
  · simp
theorem Zo_Tm_eq_neg_cm (Y : Mx N) : ParabolicPart I (Tm I d Y) = -cm d (ParabolicPart I Y) := by
  ext a b
  simp only [ParabolicPart, Tm, CompactPart, cm, mM, mU, strictBlockLowerPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, of_apply, smul_eq_mul]
  rcases lt_trichotomy (bk I a) (bk I b) with h | h | h
  · simp [h, h.ne, h.not_gt]; ring
  · simp [h, hd a b h]
  · simp [h, h.ne', h.not_gt]
theorem commutator_parabolicPart_cartanProjection {W : Mx N} (h : memParabolicAlgebra I W) : cm d (ParabolicPart I (pp W)) = cm d W := by
  have e : ParabolicPart I (pp W) = W - (2⁻¹ : ℂ) • (mM I W - mM I Wᴴ) := by
    ext a b
    simp only [ParabolicPart, pp, mM, mU, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, of_apply, smul_eq_mul]
    rcases lt_trichotomy (bk I a) (bk I b) with h1 | h1 | h1
    · simp [h1, h1.ne, h b a h1]
    · simp [h1]; ring
    · simp [h1, h1.ne', h1.not_gt, h a b h1]
  have e2 : ∀ U : Mx N, cm d ((2⁻¹ : ℂ) • (mM I U)) = 0 := fun U => by
    ext a b
    have := congrFun (congrFun (commutator_leviPart_eq_zero I d hd U) a) b
    simp only [cm, Matrix.smul_apply, of_apply, Matrix.zero_apply, smul_eq_mul] at this ⊢
    linear_combination (2⁻¹ : ℂ) * this
  rw [e, smul_sub, cm_sub, cm_sub, e2, e2]; simp
theorem Tm_hermitian {Y : Mx N} (h : Yᴴ = Y) : (Tm I d Y)ᴴ = Tm I d Y := by
  rw [Tm, cm_H, Xo_skewHermitian I h, cm_neg, neg_neg]
theorem Br_hermitian {Y V : Mx N} (hY : Yᴴ = Y) (hV : Vᴴ = V) : (Br I Y V)ᴴ = Br I Y V := by
  have sY := Xo_skewHermitian I hY
  have sV := Xo_skewHermitian I hV
  simp only [Br, conjTranspose_sub, conjTranspose_mul, hY, hV, sY, sV]
  noncomm_ring
theorem Tm_Br_leibniz {Y V : Mx N} (hY : Yᴴ = Y) (hV : Vᴴ = V) :
    Tm I d (Br I Y V) = Br I (Tm I d Y) V + Br I Y (Tm I d V) := by
  have hB := Br_hermitian I d hd hY hV
  have hT := Tm_hermitian I d hd hB
  have hTY := Tm_hermitian I d hd hY
  have hTV := Tm_hermitian I d hd hV
  set W := ParabolicPart I Y * ParabolicPart I V - ParabolicPart I V * ParabolicPart I Y with hW
  have qW : memParabolicAlgebra I W := parabolicAlgebra_sub I (parabolicAlgebra_mul I (qQ_Zo_holds I _) (qQ_Zo_holds I _)) (parabolicAlgebra_mul I (qQ_Zo_holds I _) (qQ_Zo_holds I _))
  have e1 := Zo_Tm_eq_neg_cm I d hd (Br I Y V)
  rw [← pp_commutator_Zo_eq_Br I hY hV, ← hW, commutator_parabolicPart_cartanProjection I d hd qW] at e1
  rw [← pp_Zo_of_hermitian I hT, ← pp_commutator_Zo_eq_Br I hY hV, ← hW, e1, hW, cm_comm, ← pp_commutator_Zo_eq_Br I hTY hV, ← pp_commutator_Zo_eq_Br I hY hTV, Zo_Tm_eq_neg_cm I d hd, Zo_Tm_eq_neg_cm I d hd, ← cartanProjection_add]
  congr 1; noncomm_ring
end cm
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
def TensorConvolutionCompat : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ Φ₁ Φ₂, EulerPoincareKernel (SymmetricComplexGL N) μ Φ₁ → EulerPoincareKernel (SymmetricComplexGL N) μ Φ₂ →
    kernelConvolution₂ μ (tW w Φ₁) (tW w Φ₂) = tW w (fun x => of fun P Q => ∫ y, (Φ₁ (x * y) * Φ₂ y⁻¹) P Q ∂μ)
def HtIterP : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ S A (j : ℕ), IsHomotopicToOne w μ S → Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧
    ∀ x, ((fun A' => kernelConvolution₂ μ S A')^[j] A) x - A x = dK w 1 h x
end TwistedTraceFormula
end
end
section
open MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange
def ParametricIntegralSmooth : Prop := ∀ (N : ℕ) (Z0 : (SymmetricComplexGL N).g) (f : GC N → ℂ) (c : ℝ → ℂ) (α β : ℝ), IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f → Continuous c → α ≤ β →
  IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) ∧
  (∀ Z y, dL (SymmetricComplexGL N).toLG Z (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) y =
    ∫ s in α..β, c s * dL (SymmetricComplexGL N).toLG Z (fun x => f ((SymmetricComplexGL N).ex Z0 s * x)) y) ∧
  ∀ Z y, rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) y =
    ∫ s in α..β, c s * rightLieDerivative₂ (SymmetricComplexGL N).toLG Z f ((SymmetricComplexGL N).ex Z0 s * y)
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
namespace ChainKernelIdentities
theorem s_eq : ((SymmetricComplexGL N).s : ℂ) = -1 := by
  have : (SymmetricComplexGL N).s = -1 := rfl
  rw [this]; simp
theorem signedInvolution_eq_one_kronecker : sI w = (1 : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) ⊗ₖ w.I := by
  have : (exteriorParityMatrix ℂ * Lam (((SymmetricComplexGL N).s : ℂ) • (1 : Matrix (Sy.ιP N) (Sy.ιP N) ℂ))) = 1 := by
    rw [Lam_smul_one, exteriorParityMatrix, diagonal_mul_diagonal, s_eq, ← diagonal_one]
    congr 1; funext P; rw [← mul_pow]; simp
  rw [sI, this]
theorem sI_mul_e1_comm (i : Sy.ιP N) : sI w * e1 i = e1 i * sI w := by
  rw [signedInvolution_eq_one_kronecker, e1, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem dW_mul_I_anticomm (i : Sy.ιP N) : w.dW ((SymmetricComplexGL N).Y i) * w.I = -(w.I * w.dW ((SymmetricComplexGL N).Y i)) := by
  rw [SmoothVectorEstimates.W_I, s_eq]; simp
theorem sI_mul_eW_anticomm (i : Sy.ιP N) : sI w * eW w i = -(eW w i * sI w) := by
  rw [signedInvolution_eq_one_kronecker, eW, ← mul_kronecker_mul, ← mul_kronecker_mul, dW_mul_I_anticomm]
  exact Matrix.ext fun p q => by simp [kroneckerMap_apply]
theorem tr_abs {X : Type} [Fintype X] [DecidableEq X] (S e E k L R : Matrix X X ℂ) (h1 : S * e = e * S) (h2 : S * E = -(E * S)) :
    (S * ((-(e * L) + E * k) - (-1 : ℂ) ^ 1 • (-(R * e) + k * E))).trace = -(S * e * L).trace - (S * e * R).trace := by
  have a : (S * R * e).trace = (S * e * R).trace := by
    rw [trace_mul_comm, ← mul_assoc, ← h1]
  have b : (S * k * E).trace = -(S * E * k).trace := by
    rw [trace_mul_comm, ← mul_assoc, h2, neg_mul, trace_neg, neg_neg]
  simp only [pow_one, neg_smul, one_smul, sub_neg_eq_add, mul_add, mul_neg, trace_add, trace_neg, a, b, ← mul_assoc]
  ring
theorem smE {X Y : Type} {k : GC N → Matrix X Y ℂ} (h : SmK k) (P Q) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => k x P Q := fun x => h P Q x
theorem twistedDeriv_trace_mul {X : Type} [Fintype X] [DecidableEq X] {k : GC N → Matrix X X ℂ} (hk : SmK k) (B : Matrix X X ℂ) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    twC Z (fun y => (B * k y).trace) x = (B * entrywiseLeftDeriv Z k x).trace + (B * dRm Z k x).trace := by
  have e : ∀ P Q, HasDerivAt (fun t => k ((SymmetricComplexGL N).ex Z t * x * (SymmetricComplexGL N).ex Z t) P Q) (entrywiseLeftDeriv Z k x P Q + dRm Z k x P Q) 0 := fun P Q => by
    obtain ⟨T, h1, h2, h3⟩ := (smE hk P Q).exT x
    have c : HasDerivAt (fun t => (SymmetricComplexGL N).r ((SymmetricComplexGL N).ex Z t * x * (SymmetricComplexGL N).ex Z t)) (Z.1 * (SymmetricComplexGL N).r x + (SymmetricComplexGL N).r x * Z.1) 0 := by
      have := ((cL (L := (SymmetricComplexGL N).toLG) Z x)).mul ((SymmetricComplexGL N).toLG.ex_d Z 0)
      simp only [map_mul]
      refine (((SymmetricComplexGL N).toLG.ex_d Z 0).mul_const ((SymmetricComplexGL N).r x)).mul ((SymmetricComplexGL N).toLG.ex_d Z 0) |>.congr_deriv ?_
      simp [(SymmetricComplexGL N).toLG.ex_zero]
    have := h1 _ _ 0 (by simp [(SymmetricComplexGL N).toLG.ex_zero]) c
    rw [map_add, ← h2, ← h3] at this
    exact this
  have t : HasDerivAt (fun t => (B * k ((SymmetricComplexGL N).ex Z t * x * (SymmetricComplexGL N).ex Z t)).trace) (B * (entrywiseLeftDeriv Z k x + dRm Z k x)).trace 0 := by
    simp only [trace, diag, mul_apply, Matrix.add_apply]
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (e b a).const_mul _
  rw [twC, t.deriv, mul_add, trace_add]
end ChainKernelIdentities
open ChainKernelIdentities
theorem nullHomotopicTwistedDivergence_holds : NullHomotopicTwistedDivergence w := by
  intro h hk _ x
  simp only [fk, dK, Finset.mul_sum, trace_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : twC ((SymmetricComplexGL N).Y i) (fun y => (sI w * (e1 i * h y)).trace) x =
      (sI w * e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) h x).trace + (sI w * e1 i * dRm ((SymmetricComplexGL N).Y i) h x).trace := by
    simp only [← mul_assoc]; exact twistedDeriv_trace_mul hk.sm _ _ x
  rw [e, tr_abs _ _ _ _ _ _ (sI_mul_e1_comm w i) (sI_mul_eW_anticomm w i)]
  ring
end TwistedTraceFormula
end
end
