import Gln.ForMathlib.Complements
import Gln.ForMathlib.Analysis.WeylIntegration.DiagonalTorus
import Gln.ForMathlib.Combinatorics.LabelPair.Defs

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

scoped instance instSecondCountableTopologyMatrix {m n α : Type*} [Countable m] [Countable n]
    [TopologicalSpace α] [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

scoped instance instSecondCountableTopologySubtypeMatrix {m n α : Type*} [Countable m] [Countable n]
    [TopologicalSpace α] [SecondCountableTopology α] (p : Matrix m n α → Prop) :
    SecondCountableTopology {x // p x} :=
  TopologicalSpace.Subtype.secondCountableTopology {x | p x}

scoped instance instCompactSpaceUnitaryGroup {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    CompactSpace (unitaryGroup n 𝕜) := by
  refine (isCompact_iff_compactSpace (s := (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)))).1 ?_
  have hK : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hc : IsClosed (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := isClosed_unitary
  refine IsCompact.of_isClosed_subset (X := Matrix n n 𝕜) hK hc ?_
  intro A hA i _ j _
  simpa using entry_norm_bound_of_unitary hA i j

scoped instance instIsTopologicalGroupSpecialUnitaryGroup {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] : IsTopologicalGroup (specialUnitaryGroup n 𝕜) where
  continuous_mul := continuous_mul
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _

scoped instance instCompactSpaceSpecialUnitaryGroup {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] : CompactSpace (specialUnitaryGroup n 𝕜) := by
  refine (isCompact_iff_compactSpace (s := (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)))).1 ?_
  have hU : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
    isCompact_iff_compactSpace.2 instCompactSpaceUnitaryGroup
  have h : (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) =
      (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) ∩ {A | A.det = 1} := by
    ext A; exact mem_specialUnitaryGroup_iff
  rw [h]
  exact hU.inter_right (isClosed_eq (continuous_id.matrix_det) continuous_const)

instance instCompactSpaceSuTorus (n : ℕ) : CompactSpace (suTorus n) := by
  refine (isCompact_iff_compactSpace (s := (suTorus n : Set (Fin n → Circle)))).1 ?_
  exact (isClosed_eq (continuous_finsetProd _ fun i _ => continuous_apply i)
    continuous_const).isCompact

instance instSecondCountableTopologySuTorus (n : ℕ) : SecondCountableTopology (suTorus n) :=
  TopologicalSpace.Subtype.secondCountableTopology (suTorus n : Set (Fin n → Circle))

def suAngles {n : ℕ} (θ : Fin n → ℝ) : suTorus (n + 1) :=
  ⟨Fin.snoc (α := fun _ => Circle) (fun i => Circle.exp (θ i)) (Circle.exp (-∑ i, θ i)), by
    change ∏ i, _ = (1 : Circle)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h : ∏ i, Circle.exp (θ i) = Circle.exp (∑ i, θ i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Circle.exp_add, ih]
    rw [h, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]⟩

def eigenangles {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (i : Fin n) : ℝ :=
  (((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map Complex.arg).sort (· ≤ ·)).getD i 0

abbrev Herm (n : ℕ) : Type := selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

def hermOfCoords {n : ℕ} (x : (Fin n → ℝ) × (LabelPair n → ℂ)) : Herm n :=
  ⟨of fun i j => if h : i < j then x.2 ⟨(i, j), h⟩
      else if h' : j < i then conj (x.2 ⟨(j, i), h'⟩) else (x.1 i : ℂ), by
    rw [selfAdjoint.mem_iff]
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [star_apply, h, h.not_gt]
    · subst h; simp [star_apply]
    · simp [star_apply, h, h.not_gt]⟩

def hermVolume (n : ℕ) : Measure (Herm n) := Measure.map hermOfCoords volume

def hermDiag {n : ℕ} (x : Fin n → ℝ) : Herm n :=
  ⟨diagonal fun i => (x i : ℂ), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp⟩

def hermConj {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (H : Herm n) : Herm n :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ) * H * star (U : Matrix (Fin n) (Fin n) ℂ), H.2.conjugate _⟩

theorem Herm.isHermitian {n : ℕ} (H : Herm n) : (H : Matrix (Fin n) (Fin n) ℂ).IsHermitian := H.2

def hermEigenvalues {n : ℕ} (H : Herm n) (i : Fin n) : ℝ :=
  (Herm.isHermitian H).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

def complexGaussian (v : ℝ≥0) : Measure ℂ :=
  Measure.map (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
    ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)))

def gue (n : ℕ) (v : ℝ≥0) : Measure (Herm n) :=
  Measure.map hermOfCoords
    ((Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : LabelPair n => complexGaussian v))

def alternant {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := (of fun i j => z i ^ k j).det

def delta (n : ℕ) (j : Fin n) : ℤ := (n : ℤ) - 1 - (j : ℕ)

def schur {n : ℕ} (l : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  alternant (l + delta n) z / alternant (delta n) z

def schurU {n : ℕ} (l : Fin n → ℤ) (U : unitaryGroup (Fin n) ℂ) : ℂ :=
  schur l fun i => Complex.exp (eigenangles U i * Complex.I)

end Science.WeylIntegration
