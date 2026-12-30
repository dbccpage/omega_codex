import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.BaseFieldCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {n r j : ℕ}

def eA (hrj : r < j) : Fin (j - r) × Fin r ≃ (Fin (j - 1 - r) × Fin r) ⊕ Fin r where
  toFun p := if h : p.1.val < j - 1 - r then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
  invFun := Sum.elim (fun p => (⟨p.1.val, by omega⟩, p.2)) (fun t => (⟨j - 1 - r, by omega⟩, t))
  left_inv p := by
    by_cases h : p.1.val < j - 1 - r
    · simp [h]
    · simp only [dif_neg h, Sum.elim_inr]
      ext <;> simp; omega
  right_inv s := by
    rcases s with p | t
    · simp
    · simp

def eD (hrj : r < j) (hjn : j + r ≤ n) : QL.TYd n r j ≃ QL.TYd n r (j - 1) ⊕ Fin r where
  toFun p := if h : p.1.1.val = j - 1 - r ∧ n - 2 * r ≤ p.1.2.val then Sum.inr ⟨p.1.2.val - (n - 2 * r), by omega⟩
    else Sum.inl ⟨p.1, p.2.1, by omega⟩
  invFun := Sum.elim (fun p => ⟨p.1, p.2.1, by have := p.2.2; omega⟩)
    (fun t => ⟨(⟨j - 1 - r, by omega⟩, ⟨n - 2 * r + t.val, by omega⟩), by simp only [Fin.lt_def]; omega, by dsimp only; omega⟩)
  left_inv p := by
    by_cases h : p.1.1.val = j - 1 - r ∧ n - 2 * r ≤ p.1.2.val
    · show Sum.elim _ _ (dite _ _ _) = p
      rw [dif_pos h, Sum.elim_inr]
      apply Subtype.ext; ext <;> simp <;> omega
    · show Sum.elim _ _ (dite _ _ _) = p
      rw [dif_neg h, Sum.elim_inl]
  right_inv s := by
    rcases s with p | t
    · have : ¬(p.1.1.val = j - 1 - r ∧ n - 2 * r ≤ p.1.2.val) := by have := p.2.2; omega
      show dite _ _ _ = _
      simp
      intro h
      omega
    · show dite _ _ _ = _
      simp only [Sum.elim_inr]
      split_ifs with h
      · simp
      · exact absurd ⟨rfl, by omega⟩ h

def eK (hrj : r < j) (hjn : j + r ≤ n) : QL.TYk n r (j - 1) ≃ QL.TYk n r j ⊕ Fin r where
  toFun p := if h : p.1.1.val = j - 1 - r then Sum.inr ⟨p.1.2.val - (n - 2 * r), by have := p.2; omega⟩
    else Sum.inl ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩
  invFun := Sum.elim (fun p => ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩)
    (fun t => ⟨(⟨j - 1 - r, by omega⟩, ⟨n - 2 * r + t.val, by omega⟩), by simp only [Fin.lt_def]; omega, by dsimp only; omega,
      by dsimp only; omega⟩)
  left_inv p := by
    by_cases h : p.1.1.val = j - 1 - r
    · show Sum.elim _ _ (dite _ _ _) = p
      rw [dif_pos h, Sum.elim_inr]
      have := p.2
      apply Subtype.ext; ext <;> simp <;> omega
    · show Sum.elim _ _ (dite _ _ _) = p
      rw [dif_neg h, Sum.elim_inl]
  right_inv s := by
    rcases s with p | t
    · have : ¬(p.1.1.val = j - 1 - r) := by have := p.2; omega
      show dite _ _ _ = _
      simp [this]
    · show dite _ _ _ = _
      simp only [Sum.elim_inr]
      split_ifs with h
      · simp
      · exact absurd rfl h

def eZ (hrj : r < j) (hjn : j + r ≤ n) : Fin r × Fin (n - (j - 1) - 1) ≃ Fin r ⊕ (Fin r × Fin (n - j - 1)) where
  toFun p := if h : p.2.val = 0 then Sum.inl p.1 else Sum.inr (p.1, ⟨p.2.val - 1, by omega⟩)
  invFun := Sum.elim (fun t => (t, ⟨0, by have := t.isLt; omega⟩)) (fun p => (p.1, ⟨p.2.val + 1, by omega⟩))
  left_inv p := by
    by_cases h : p.2.val = 0
    · simp only [dif_pos h, Sum.elim_inl]; ext <;> simp [h]
    · simp only [dif_neg h, Sum.elim_inr]; ext <;> simp; omega
  right_inv s := by
    rcases s with t | p
    · simp
    · simp

end ArtinGaloisProofs.QuadraticExtensionCoordinates
