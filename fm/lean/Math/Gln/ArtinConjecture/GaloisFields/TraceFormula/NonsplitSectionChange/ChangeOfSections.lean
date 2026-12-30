import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.RealImaginaryParts
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

def L1 (p : Q.SectionCoordinates n r j) : Matrix (Fin n) (Fin n) Q.x.K := Q.uJ n r j p.1 p.2.1 p.2.2.1 (fun _ => 0)

theorem L1_up (p : Q.SectionCoordinates n r j) (i c : Fin n) (hi : i.val < r) : L1 Q p i c = if i = c then 1 else 0 := by
  simp only [L1, QL.uJ, of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem L1_below (p : Q.SectionCoordinates n r j) (i c : Fin n) (h : c.val < i.val) (hc : r ≤ c.val) : L1 Q p i c = 0 := by
  simp only [L1, QL.uJ, of_apply]
  split_ifs with h1 <;> first | rfl | (exfalso; omega) | (subst h1; exact absurd h (lt_irrefl _))

theorem L1_diag (p : Q.SectionCoordinates n r j) (i : Fin n) : L1 Q p i i = 1 := by
  simp [L1, QL.uJ]

theorem sectionPart_apply_lowerLeft (p : Q.SectionCoordinates n r j) (i c : Fin n) (hi : r ≤ i.val) (hc : c.val < r) :
    L1 Q p i c = if h : i.val < j then Q.δv * Q.e.f (p.1 (⟨i.val - r, by omega⟩, ⟨c.val, hc⟩)) else 0 := by
  simp only [L1, QL.uJ, of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem L1_lr (p : Q.SectionCoordinates n r j) (i c : Fin n) (hi : r ≤ i.val) (hic : i.val < c.val) :
    L1 Q p i c = if h2 : j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r then
      p.2.2.1 ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2.1, h2.2⟩
    else Q.δv * Q.e.f (p.2.1 ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩) := by
  simp only [L1, QL.uJ, of_apply]
  rw [if_neg (by intro h; rw [h] at hic; omega), dif_pos ⟨hi, by omega, hic⟩]

def concatenatedUnipotentEntry (z' : Fin r → Q.x.K) (z1 : Fin r × Fin (n - j - 1) → Q.x.K) (t : Fin r) (c : Fin n) : Q.x.K :=
  if c.val = j then z' t else if h : j < c.val then z1 (t, ⟨c.val - j - 1, by omega⟩) else 0

def vv (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (c : Fin n) : Q.x.K :=
  ∑ t, x t * concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 t c

def SectionRealPartRows (p : Q.SectionCoordinates n r j) : Matrix (Fin n) (Fin n) Q.y.K := of fun s c =>
  if j ≤ s.val ∧ j ≤ c.val then re Q (L1 Q p s c) else if s = c then 1 else 0

def w2 (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Fin n → Q.y.K :=
  Matrix.vecMul (fun s => im Q (vv Q x q s)) (SectionRealPartRows Q q.1)⁻¹

def qq (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) : Q.y.K :=
  if c.val < j then 0 else
  if h : i.val + 1 = j ∧ r ≤ i.val then
    (if h2 : c.val < n - r then -re Q (vv Q x q c)
     else q.1.1 (⟨i.val - r, by omega⟩, ⟨c.val - (n - r), by omega⟩) - im Q (x ⟨c.val - (n - r), by omega⟩))
  else if h : r ≤ i.val ∧ i.val + 1 < j ∧ j ≤ n then
    -(d2 Q * im Q (L1 Q q.1 i ⟨j - 1, by omega⟩) * w2 Q x q c)
  else 0

def SectionChangeMatrix (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K :=
  (of (qq Q x q)).map Q.e.f

def SectionChangeLowerBlock (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K := of fun i t =>
  if h : r ≤ i.val ∧ i.val < j ∧ t.val < r ∧ j ≤ n then
    Q.e.f (re Q (L1 Q q.1 i ⟨j - 1, by omega⟩ * x ⟨t.val, h.2.2.1⟩)) else 0

def BaseOrbitNilpotent (n r : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if n - r ≤ i.val ∧ c.val < r ∧ i.val = n - r + c.val then 1 else 0

def gS (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K :=
  1 + SectionChangeMatrix Q x q + SectionChangeLowerBlock Q x q

def SectionChangeMatrix₂ (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K :=
  gS Q x q + Q.δv • (BaseOrbitNilpotent Q n r * gS Q x q - gS Q x q * BaseOrbitNilpotent Q n r)

def ConjugateRowRemainder (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 0 else if i.val + 1 = j then (if h : c.val < r then -x ⟨c.val, h⟩ else vv Q x q c) else 0

def V0 (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K :=
  SectionChangeMatrix₂ Q x q * L1 Q q.1 * (1 + ConjugateRowRemainder Q x q)

end ArtinGaloisProofs.QuadraticExtensionCoordinates
