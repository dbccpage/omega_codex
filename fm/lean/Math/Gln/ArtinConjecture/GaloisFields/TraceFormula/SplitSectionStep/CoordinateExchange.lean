import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.HeightDependence
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

abbrev I6 (n r m : ℕ) : Type := (Fin (m - r) × Fin r) ⊕ (QL.TYd n r m ⊕ ((QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1))) ⊕
  (QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1)))))

variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
include hr hj

def fwd : FlatSectionIndex n r j → I6 n r (j - 1)
  | .inl (.inl p) => if h : p.1.val + r < j - 1 then .inl (⟨p.1.val, by omega⟩, p.2) else
      .inr (.inr (.inr (.inl ⟨(⟨j - 1 - r, by omega⟩, ⟨n - 2 * r + p.2.val, by omega⟩),
        by simp only [Fin.lt_def]; omega, by simp only; omega, by simp only; omega⟩)))
  | .inl (.inr (.inl p)) => if h : p.1.1.val = j - 1 - r ∧ n - 2 * r ≤ p.1.2.val then
      .inr (.inr (.inl (.inl ⟨p.1, p.2.1, by omega, by omega⟩))) else
      .inr (.inl ⟨p.1, p.2.1, by have := p.2.2; omega⟩)
  | .inl (.inr (.inr (.inl (.inl p)))) => .inr (.inr (.inl (.inl ⟨p.1, p.2.1, by have := p.2.2; omega, by have := p.2.2; omega⟩)))
  | .inl (.inr (.inr (.inl (.inr p)))) => .inr (.inr (.inl (.inr (p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩))))
  | .inl (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inr (.inl ⟨p.1, p.2.1, by have := p.2.2; omega, by have := p.2.2; omega⟩)))
  | .inl (.inr (.inr (.inr (.inr p)))) => .inr (.inr (.inr (.inr (p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩))))
  | .inr (.inl i) => .inr (.inr (.inl (.inr (i, ⟨0, by have := i.isLt; omega⟩))))
  | .inr (.inr i) => .inr (.inr (.inr (.inr (i, ⟨0, by have := i.isLt; omega⟩))))

def bwd : I6 n r (j - 1) → FlatSectionIndex n r j
  | .inl p => .inl (.inl (⟨p.1.val, by omega⟩, p.2))
  | .inr (.inl p) => .inl (.inr (.inl ⟨p.1, p.2.1, by have := p.2.2; omega⟩))
  | .inr (.inr (.inl (.inl p))) => if h : p.1.1.val = j - 1 - r then
      .inl (.inr (.inl ⟨p.1, p.2.1, by omega⟩)) else
      .inl (.inr (.inr (.inl (.inl ⟨p.1, p.2.1, by have := p.2.2; omega, by have := p.2.2; omega⟩))))
  | .inr (.inr (.inl (.inr p))) => if h : p.2.val = 0 then .inr (.inl p.1) else
      .inl (.inr (.inr (.inl (.inr (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)))))
  | .inr (.inr (.inr (.inl p))) => if h : p.1.1.val = j - 1 - r then
      .inl (.inl (⟨j - 1 - r, by omega⟩, ⟨p.1.2.val - (n - 2 * r), by have := p.1.2.isLt; have := p.2.2; omega⟩)) else
      .inl (.inr (.inr (.inr (.inl ⟨p.1, p.2.1, by have := p.2.2; omega, by have := p.2.2; omega⟩))))
  | .inr (.inr (.inr (.inr p))) => if h : p.2.val = 0 then .inr (.inr p.1) else
      .inl (.inr (.inr (.inr (.inr (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)))))

theorem backward_forward_flatSectionIndex (s : FlatSectionIndex n r j) : bwd hr hj (fwd hr hj s) = s := by
  rcases s with ((p | (p | ((p | p) | (p | p)))) | (i | i)) <;> simp only [fwd] <;> (try split_ifs) <;>
    simp only [bwd] <;> (try split_ifs) <;> simp_all [Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff] <;> omega

theorem forward_backward_sixfoldIndex (t : I6 n r (j - 1)) : fwd hr hj (bwd hr hj t) = t := by
  rcases t with (p | (p | ((p | p) | (p | p)))) <;> simp only [bwd] <;> (try split_ifs) <;>
    simp only [fwd] <;> (try split_ifs) <;> (try simp_all [Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff]) <;> omega

end ArtinGaloisProofs.TriangularShearMeasure
