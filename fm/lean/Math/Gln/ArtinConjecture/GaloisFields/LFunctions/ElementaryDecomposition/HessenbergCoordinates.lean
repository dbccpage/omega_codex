import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.CompanionMatrix
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.MeasurePreservingMaps
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.UniformlyLocallyConstant
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.UnipotentInverse
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

def toS (s : HessenbergIndex n) : UnipotentIndex n ⊕ Fin n :=
  if h : s.1.2.val + 1 < n then
    Sum.inl ⟨(s.1.1, ⟨s.1.2.val + 1, h⟩), by
      have := s.2; rw [Fin.le_def] at this; rw [Fin.lt_def]; simp only; omega⟩
  else Sum.inr s.1.1

def ofS : UnipotentIndex n ⊕ Fin n → HessenbergIndex n
  | Sum.inl s => ⟨(s.1.1, ⟨s.1.2.val - 1, by have := s.1.2.isLt; omega⟩), by
      have := s.2; rw [Fin.lt_def] at this; rw [Fin.le_def]; simp only; omega⟩
  | Sum.inr i => ⟨(i, ⟨n - 1, by have := i.isLt; omega⟩), by
      rw [Fin.le_def]; simp only; have := i.isLt; omega⟩

def eqv (n : ℕ) : UnipotentIndex n ⊕ Fin n ≃ HessenbergIndex n where
  toFun := ofS
  invFun := toS
  left_inv := by
    rintro (⟨⟨i, j⟩, h⟩ | i)
    · have hij : i.val < j.val := h
      have h1 : j.val - 1 + 1 < n := by have := j.isLt; omega
      dsimp only [toS, ofS]
      rw [dif_pos h1]
      refine congrArg Sum.inl (Subtype.ext (Prod.ext rfl (Fin.ext ?_)))
      simp only; omega
    · have h1 : ¬ (n - 1 + 1 < n) := by omega
      simp [ofS, toS, h1]
  right_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    by_cases h1 : j.val + 1 < n
    · simp only [toS, h1, dite_true, ofS]
      congr 2
    · simp only [toS, h1, dite_false, ofS]
      have : j.val = n - 1 := by have := j.isLt; omega
      congr 2; ext; simp [this]

theorem eqv_symm (s : HessenbergIndex n) : (eqv n).symm s = toS s := rfl

def HessenbergReindexing (n : ℕ) (x : LocalCorrespondence.LF) : (UnipotentIndex n → x.K) × (Fin n → x.K) → (HessenbergIndex n → x.K) := fun p =>
  (MeasurableEquiv.piCongrLeft (fun _ : HessenbergIndex n => x.K) (eqv n))
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : UnipotentIndex n ⊕ Fin n => x.K)).symm p)

theorem Lm_apply (p : (UnipotentIndex n → x.K) × (Fin n → x.K)) (s : HessenbergIndex n) :
    HessenbergReindexing n x p s = Sum.elim p.1 p.2 (toS s) := by
  have h := (eqv n).apply_symm_apply s
  conv_lhs => rw [← h]
  simp only [HessenbergReindexing, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [eqv_symm]
  rcases toS s with a | a <;> rfl

theorem Lm_mp (D : LocalCorrespondence.Ms x) : MeasurePreserving (HessenbergReindexing n x)
    ((Measure.pi fun _ : UnipotentIndex n => D.dx).prod (Measure.pi fun _ : Fin n => D.dx))
    (Measure.pi fun _ : HessenbergIndex n => D.dx) := by
  have := D.haar
  exact (measurePreserving_piCongrLeft (fun _ : HessenbergIndex n => D.dx) (eqv n)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : UnipotentIndex n ⊕ Fin n => D.dx))

end ArtinGaloisProofs.z6dec
