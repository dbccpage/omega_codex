import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Shear
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ProductReduction
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

section Split
variable {K : Type} [MeasurableSpace K]

def splitE {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ) : (γ → K) ≃ᵐ (α → K) × (β → K) :=
  (MeasurableEquiv.piCongrLeft (fun _ : γ => K) e).symm.trans (MeasurableEquiv.sumPiEquivProdPi fun _ : α ⊕ β => K)

theorem splitE_apply {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ) (f : γ → K) :
    splitE e f = (fun a => f (e (Sum.inl a)), fun b => f (e (Sum.inr b))) := by
  simp [splitE, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.piCongrLeft_symm_apply]

theorem splitE_symm_apply {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ)
    (p : (α → K) × (β → K)) : (splitE e).symm p = fun c => Sum.elim p.1 p.2 (e.symm c) := by
  rw [MeasurableEquiv.symm_apply_eq, splitE_apply]
  ext a <;> simp

theorem split_mp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ) (μ : Measure K) [SigmaFinite μ] :
    MeasurePreserving (splitE e) (Measure.pi fun _ : γ => μ)
      ((Measure.pi fun _ : α => μ).prod (Measure.pi fun _ : β => μ)) :=
  (measurePreserving_sumPiEquivProdPi fun _ : α ⊕ β => μ).comp (measurePreserving_piCongrLeft (fun _ : γ => μ) e).symm

end Split

def lastRowSumEquiv {m m' r : ℕ} (h : m' = m + 1) : (Fin m × Fin r) ⊕ Fin r ≃ Fin m' × Fin r where
  toFun := Sum.elim (fun t => (⟨t.1.val, by omega⟩, t.2)) (fun c => (⟨m, by omega⟩, c))
  invFun t := if h' : t.1.val < m then Sum.inl (⟨t.1.val, h'⟩, t.2) else Sum.inr t.2
  left_inv := by
    rintro (⟨a, b⟩ | c)
    · simp
    · simp
  right_inv := by
    rintro ⟨a, b⟩
    by_cases h' : a.val < m
    · simp [h']
    · simp only [h', dite_false, Sum.elim_inr, Prod.mk.injEq, and_true]
      ext; simp; omega

section Idx
variable {n r j : ℕ}

def tydLevelSplitEquiv (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n) (hl : n < j + r) :
    QL.TYd n r (j - 1) ⊕ Fin (n - j) ≃ QL.TYd n r j where
  toFun := Sum.elim (fun p => ⟨p.1, by
      have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩)
    (fun c => ⟨(⟨j - 1 - r, by omega⟩, ⟨j - r + c.val, by omega⟩), by simp only [Fin.lt_def]; omega⟩)
  invFun p := if h : p.1.1.val = j - 1 - r then Sum.inr ⟨p.1.2.val - (j - r), by
      have := p.2; have := p.1.2.isLt; simp only [Fin.lt_def] at *; omega⟩
    else Sum.inl ⟨p.1, by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩
  left_inv := by
    rintro (p | c)
    · have hp := p.2; simp only [Fin.lt_def] at hp
      show (if h : _ then _ else _) = _
      split
      · rename_i h; simp only [Sum.elim_inl] at h; omega
      · rfl
    · show (if h : _ then _ else _) = _
      split
      · exact congrArg Sum.inr (Fin.ext (by simp))
      · rename_i h; simp at h
  right_inv := by
    rintro ⟨⟨a, b⟩, hp⟩
    by_cases h : a.val = j - 1 - r
    · simp only [h, dite_true, Sum.elim_inr]
      have := hp; simp only [Fin.lt_def] at this
      apply Subtype.ext; simp only; ext <;> simp <;> omega
    · simp only [h, dite_false, Sum.elim_inl]

def tykLevelSplitEquiv (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n) (hl : n < j + r) :
    QL.TYk n r j ⊕ Fin (n - j) ≃ QL.TYk n r (j - 1) where
  toFun := Sum.elim (fun p => ⟨p.1, by
      have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩)
    (fun c => ⟨(⟨j - 1 - r, by omega⟩, ⟨j - r + c.val, by omega⟩), by simp only [Fin.lt_def]; omega⟩)
  invFun p := if h : p.1.1.val = j - 1 - r then Sum.inr ⟨p.1.2.val - (j - r), by
      have := p.2; have := p.1.2.isLt; simp only [Fin.lt_def] at *; omega⟩
    else Sum.inl ⟨p.1, by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩
  left_inv := by
    rintro (p | c)
    · have hp := p.2; simp only [Fin.lt_def] at hp
      show (if h : _ then _ else _) = _
      split
      · rename_i h; simp only [Sum.elim_inl] at h; omega
      · rfl
    · show (if h : _ then _ else _) = _
      split
      · exact congrArg Sum.inr (Fin.ext (by simp))
      · rename_i h; simp at h
  right_inv := by
    rintro ⟨⟨a, b⟩, hp⟩
    by_cases h : a.val = j - 1 - r
    · simp only [h, dite_true, Sum.elim_inr]
      have := hp; simp only [Fin.lt_def] at this
      apply Subtype.ext; simp only; ext <;> simp <;> omega
    · simp only [h, dite_false, Sum.elim_inl]
end Idx

end ArtinGaloisProofs.StepLeftSideReduction
