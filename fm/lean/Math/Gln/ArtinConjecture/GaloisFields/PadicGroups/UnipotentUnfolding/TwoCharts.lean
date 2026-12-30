import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.UnitriangularMaps
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF}

def eL (m : ℕ) : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) ≃ ArtinGalois.EllipticWhittakerLocal.QL.Tri m ⊕ Fin m where
  toFun p := if h : p.1.2.val = m then Sum.inr ⟨p.1.1.val, by have := Fin.lt_def.1 p.2; omega⟩
    else Sum.inl ⟨(⟨p.1.1.val, by have := Fin.lt_def.1 p.2; have := p.1.2.isLt; omega⟩,
      ⟨p.1.2.val, by have := p.1.2.isLt; omega⟩), Fin.lt_def.2 (Fin.lt_def.1 p.2)⟩
  invFun q := Sum.elim (fun p => ⟨(⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, by omega⟩), Fin.lt_def.2 (Fin.lt_def.1 p.2)⟩)
    (fun i => ⟨(⟨i.val, by omega⟩, ⟨m, by omega⟩), Fin.lt_def.2 i.isLt⟩) q
  left_inv p := by
    by_cases h : p.1.2.val = m
    · simp only [h, dif_pos, Sum.elim_inr]
      exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext h.symm))
    · simp only [h, dif_neg, not_false_eq_true, Sum.elim_inl]
  right_inv q := by
    rcases q with p | i
    · have : p.1.2.val ≠ m := p.1.2.isLt.ne
      simp [this]
    · simp

def eR (m : ℕ) : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) ≃ ArtinGalois.EllipticWhittakerLocal.QL.Tri m ⊕ Fin m where
  toFun p := if h : p.1.1.val = 0 then Sum.inr ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩
    else Sum.inl ⟨(⟨p.1.1.val - 1, by have := Fin.lt_def.1 p.2; have := p.1.2.isLt; omega⟩,
      ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩), Fin.lt_def.2 (by have := Fin.lt_def.1 p.2; simp; omega)⟩
  invFun q := Sum.elim (fun p => ⟨(⟨p.1.1.val + 1, by omega⟩, ⟨p.1.2.val + 1, by omega⟩),
      Fin.lt_def.2 (by have := Fin.lt_def.1 p.2; simp; omega)⟩)
    (fun i => ⟨(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩), Fin.lt_def.2 (by simp)⟩) q
  left_inv p := by
    have hl := Fin.lt_def.1 p.2
    by_cases h : p.1.1.val = 0
    · simp only [h, dif_pos, Sum.elim_inr]
      exact Subtype.ext (Prod.ext (Fin.ext h.symm) (Fin.ext (by simp; omega)))
    · simp only [h, dif_neg, not_false_eq_true, Sum.elim_inl]
      exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  right_inv q := by
    rcases q with p | i
    · simp
    · simp

def cL (m : ℕ) (q : (ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) × (Fin m → x.K)) : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) → x.K :=
  fun p => Sum.elim q.1 q.2 (eL m p)
def cR (m : ℕ) (q : (ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) × (Fin m → x.K)) : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) → x.K :=
  fun p => Sum.elim q.1 q.2 (eR m p)

theorem cL_pres (D : Ms x) (m : ℕ) : MeasurePreserving (cL (x := x) m)
    ((Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx).prod (Measure.pi fun _ : Fin m => D.dx))
    (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) := by
  have := D.haar
  have h1 := (measurePreserving_sumPiEquivProdPi (fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m ⊕ Fin m => D.dx)).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) (eL m).symm
  convert h2.comp h1 using 1
  funext q p
  simp [cL, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  generalize eL m p = s
  rcases s with a | a <;> rfl

theorem measurePreserving_cR (D : Ms x) (m : ℕ) : MeasurePreserving (cR (x := x) m)
    ((Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx).prod (Measure.pi fun _ : Fin m => D.dx))
    (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) := by
  have := D.haar
  have h1 := (measurePreserving_sumPiEquivProdPi (fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m ⊕ Fin m => D.dx)).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) (eR m).symm
  convert h2.comp h1 using 1
  funext q p
  simp [cR, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  generalize eR m p = s
  rcases s with a | a <;> rfl

end ArtinGaloisProofs.z6swap
