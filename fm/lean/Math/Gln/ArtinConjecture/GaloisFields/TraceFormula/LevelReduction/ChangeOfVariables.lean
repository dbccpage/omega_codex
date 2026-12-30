import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.SumSplitting
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

abbrev IsLevelReductionRange (n r j : ℕ) : Prop := 2 * r < n ∧ r < j ∧ j < n ∧ n < j + r

abbrev FixedSectionParams (n r j : ℕ) : Type := ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
  ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))
abbrev LowerBlockParams (r j : ℕ) : Type := (Fin (j - 1 - r) × Fin r → Q.x.K) × (Fin r → Q.x.K)
abbrev UpperBlockParams (n r j : ℕ) : Type := (QL.TYd n r (j - 1) → Q.x.K) × (Fin (n - j) → Q.x.K)
abbrev BlockSectionParams (n r j : ℕ) : Type := LowerBlockParams Q r j × (UpperBlockParams Q n r j × FixedSectionParams Q n r j)
abbrev RowVectorPair (n r j : ℕ) : Type := (Fin r → Q.x.K) × (Fin (n - j) → Q.x.K)

abbrev muRest (n r j : ℕ) : Measure (FixedSectionParams Q n r j) :=
  ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
    ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
abbrev muCore (n r j : ℕ) (ν : Measure Q.x.K) : Measure (BlockSectionParams Q n r j) :=
  ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => ν)).prod
    (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => ν)).prod (muRest Q n r j))
abbrev muExt (n r j : ℕ) : Measure (RowVectorPair Q n r j) := (Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)

variable {Q}

def colY {n r j : ℕ} (H : IsLevelReductionRange n r j) (yd : QL.TYd n r (j - 1) → Q.x.K) (i : Fin (j - 1 - r)) : Q.x.K :=
  yd ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨j - 1 - r, by omega⟩), by
    have := i.isLt; simp only [Fin.lt_def]; omega⟩
def sV {n r j : ℕ} (H : IsLevelReductionRange n r j) (y : Fin r → Q.x.K) (Z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (c : Fin (n - j)) : Q.x.K :=
  ∑ i, y i * Z (i, ⟨c.val, by have := c.isLt; omega⟩)
def shY {n r j : ℕ} (H : IsLevelReductionRange n r j) (s : Fin (n - j) → Q.x.K) (yd : QL.TYd n r (j - 1) → Q.x.K) :
    QL.TYd n r (j - 1) → Q.x.K := fun p =>
  yd p + (if h : j - r ≤ p.1.2.val then yd ⟨(p.1.1, ⟨j - 1 - r, by omega⟩), by
      have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ * s ⟨p.1.2.val - (j - r), by have := p.1.2.isLt; omega⟩
    else 0)
def YkM {n r j : ℕ} (H : IsLevelReductionRange n r j) (yk : QL.TYk n r j → Q.x.K) : Matrix (Fin (n - j)) (Fin (n - j)) Q.x.K :=
  fun a b => if h : a.val < b.val then yk ⟨(⟨j - r + a.val, by have := a.isLt; omega⟩, ⟨j - r + b.val, by
    have := b.isLt; omega⟩), by simp only [Fin.lt_def]; omega⟩ else 0
def y2F {n r j : ℕ} (ξ y : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) : Fin r → Q.x.K := fun c =>
  y c - ξ c - (if c.val + 1 = j + r - n then 2 * Q.dv else 0) +
    (if h : j + r - n ≤ c.val then 2 * Q.dv * t ⟨c.val - (j + r - n), by omega⟩ else 0)

theorem det_one_add_baseCoordMatrix {n r j : ℕ} (H : IsLevelReductionRange n r j) (yk : QL.TYk n r j → Q.x.K) : (1 + YkM H yk).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [YkM]
  · intro a b hab
    have hab' : b.val < a.val := hab
    simp only [Matrix.add_apply, Matrix.one_apply, YkM]
    rw [if_neg (fun e => by rw [e] at hab'; omega), dif_neg (by omega), add_zero]

def uniM {n r j : ℕ} (H : IsLevelReductionRange n r j) (yk : QL.TYk n r j → Q.x.K) : Q.x.G (n - j) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + YkM H yk) (by rw [det_one_add_baseCoordMatrix]; exact one_ne_zero)

variable (Q)
def f2 {n r j : ℕ} (H : IsLevelReductionRange n r j) (e : RowVectorPair Q n r j) (R : FixedSectionParams Q n r j) (P : UpperBlockParams Q n r j) : UpperBlockParams Q n r j :=
  (shY H (sV H e.1 R.1.2) P.1, P.2 + (sV H e.1 R.1.2 + e.2 ᵥ* (uniM H R.1.1).val))
def f1 {n r j : ℕ} (H : IsLevelReductionRange n r j) (g₂ : Q.x.G r) (e : RowVectorPair Q n r j) (Y : UpperBlockParams Q n r j × FixedSectionParams Q n r j)
    (P : LowerBlockParams Q r j) : LowerBlockParams Q r j :=
  (P.1 + (fun q => -(colY H Y.1.1 q.1 * e.1 q.2)), y2F (Q := Q) P.2 e.1 e.2 ᵥ* g₂.val)
def core1 {n r j : ℕ} (H : IsLevelReductionRange n r j) (g₂ : Q.x.G r) (e : RowVectorPair Q n r j) (c : BlockSectionParams Q n r j) : BlockSectionParams Q n r j :=
  (f1 Q H g₂ e (f2 Q H e c.2.2 c.2.1, c.2.2) c.1, (f2 Q H e c.2.2 c.2.1, c.2.2))
def f3 {n r j : ℕ} (H : IsLevelReductionRange n r j) (a₁ g₂ : Q.x.G r) (c : BlockSectionParams Q n r j) (e : RowVectorPair Q n r j) : RowVectorPair Q n r j :=
  (e.1 ᵥ* a₁.val, e.2 ᵥ* (uniM H c.2.2.2.1).val + sV H (c.1.2 ᵥ* (g₂⁻¹).val) c.2.2.2.2)
def Sig {n r j : ℕ} (H : IsLevelReductionRange n r j) (a₁ g₂ : Q.x.G r) (w : BlockSectionParams Q n r j × RowVectorPair Q n r j) :
    BlockSectionParams Q n r j × RowVectorPair Q n r j :=
  let w1 := (core1 Q H g₂ w.2 w.1, w.2)
  (w1.1, f3 Q H a₁ g₂ w1.1 w1.2)

end ArtinGaloisProofs.StepLeftSideReduction
