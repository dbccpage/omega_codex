import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.Characters
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

def lastColumnsSplit (n r : ℕ) (h : 2 * r < n) : QL.UpperTriangularTailIndex n r ≃ (Fin (n - 2 * r) × Fin r) ⊕ QL.Tri r where
  toFun p := if hp : p.1.1.val < n - 2 * r then
      .inl (⟨p.1.1.val, hp⟩, ⟨p.1.2.val - (n - 2 * r), by have := p.1.2.isLt; omega⟩)
    else .inr ⟨(⟨p.1.1.val - (n - 2 * r), by have := p.1.1.isLt; omega⟩, ⟨p.1.2.val - (n - 2 * r), by have := p.1.2.isLt; omega⟩),
      Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2.1; omega)⟩
  invFun s := match s with
    | .inl q => ⟨(⟨q.1.val, by omega⟩, ⟨n - 2 * r + q.2.val, by omega⟩), Fin.mk_lt_mk.2 (by omega), by (try simp only); omega⟩
    | .inr q => ⟨(⟨n - 2 * r + q.1.1.val, by omega⟩, ⟨n - 2 * r + q.1.2.val, by omega⟩),
        Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2; omega), by (try simp only); omega⟩
  left_inv p := by
    have h2 := p.2.2
    by_cases hp : p.1.1.val < n - 2 * r
    · simp only [hp, ↓reduceDIte]; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
    · simp only [hp, ↓reduceDIte]; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv s := by
    rcases s with q | q
    · simp only [q.1.isLt, ↓reduceDIte]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp
    · have : ¬ n - 2 * r + q.1.1.val < n - 2 * r := by omega
      simp only [this, ↓reduceDIte]; congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp

def outerIndexSplit (n r : ℕ) (h : 2 * r < n) : QL.OffBlockIndex n r ≃ (Fin r ⊕ (Fin r × Fin (n - r - 1))) ⊕ (Fin (n - 2 * r) × Fin r) where
  toFun q := if hi : q.1.1.val < r then
      (if hj : q.1.2.val = r then .inl (.inl ⟨q.1.1.val, hi⟩)
       else .inl (.inr (⟨q.1.1.val, hi⟩, ⟨q.1.2.val - r - 1, by have := q.1.2.isLt; omega⟩)))
    else .inr (⟨q.1.1.val - r, by have := q.2.2.2.1; omega⟩,
      ⟨q.1.2.val - (n - r), by have := q.1.2.isLt; omega⟩)
  invFun s := match s with
    | .inl (.inl i) => ⟨(⟨i.val, by omega⟩, ⟨r, by omega⟩), Fin.mk_lt_mk.2 i.isLt, by (try simp only); omega,
        by (try simp only); omega, by (try simp only); omega⟩
    | .inl (.inr q) => ⟨(⟨q.1.val, by omega⟩, ⟨r + 1 + q.2.val, by omega⟩), Fin.mk_lt_mk.2 (by omega),
        by (try simp only); omega, by (try simp only); omega, by (try simp only); omega⟩
    | .inr q => ⟨(⟨r + q.1.val, by omega⟩, ⟨n - r + q.2.val, by omega⟩), Fin.mk_lt_mk.2 (by omega),
        by (try simp only); omega, by (try simp only); omega, by (try simp only); omega⟩
  left_inv q := by
    have h1 := Fin.lt_def.1 q.2.1
    have h2 := q.2.2.1
    have h3 := q.2.2.2.1
    have h4 := q.2.2.2.2
    by_cases hi : q.1.1.val < r
    · by_cases hj : q.1.2.val = r
      · simp only [hi, hj, ↓reduceDIte]; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
      · simp only [hi, hj, ↓reduceDIte]; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
    · simp only [hi, ↓reduceDIte]; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv s := by
    rcases s with (i | q) | q
    · simp [i.isLt]
    · have : ¬ r + 1 + q.2.val = r := by omega
      simp only [q.1.isLt, this, ↓reduceDIte]; congr 2; apply Prod.ext <;> apply Fin.ext <;> simp; omega
    · have : ¬ r + q.1.val < r := by omega
      simp only [this, ↓reduceDIte]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp

def middleIndexEquiv (n r : ℕ) : QL.InertMiddleCoordinates n r ≃ QL.TA n r where
  toFun q := ⟨(⟨q.1.1.val - r, by have := q.2.2.1; have := q.1.1.isLt; omega⟩, ⟨q.1.2.val - r, by have := q.2.2.2; omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2.1; have := q.2.2.1; omega), by (try simp only); have := q.2.2.2; omega⟩
  invFun p := ⟨(⟨r + p.1.1.val, by have := p.1.1.isLt; omega⟩, ⟨r + p.1.2.val, by have := p.1.2.isLt; omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2.1; omega), by (try simp only); omega, by (try simp only); have := p.2.2; omega⟩
  left_inv q := by
    have := q.2.2.1
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv p := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp

end ArtinGaloisProofs.SplitUnfolding
