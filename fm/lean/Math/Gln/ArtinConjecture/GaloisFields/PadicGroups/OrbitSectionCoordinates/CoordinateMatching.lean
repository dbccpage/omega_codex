import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.BlockFactorisation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.MatchingEntries
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im BaseFieldSectionIndex baseFieldCoordEquiv baseFieldCoordProdEquiv kE)

variable {n r j L : ℕ}

abbrev I1 (n r j L : ℕ) : Type := Fin L ⊕ BaseFieldSectionIndex n r (j - 1)
abbrev I2 (n r j : ℕ) : Type := BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r)

def AdmissibleParameters (n r j L : ℕ) : Prop := r < j ∧ j < n ∧ j + r = n + L ∧ 2 * r < n ∧ 1 ≤ L

theorem AdmissibleParameters.f1 (o : AdmissibleParameters n r j L) : n - 2 * r + (j + r - n) = j - r := by obtain ⟨_, _, _, _, _⟩ := o; omega
theorem AdmissibleParameters.f2 (o : AdmissibleParameters n r j L) : n - 2 * r + (j - 1 + r - n) = j - 1 - r := by obtain ⟨_, _, _, _, _⟩ := o; omega

def fX (o : AdmissibleParameters n r j L) (p : Fin (j - r) × Fin r) : I1 n r j L :=
  if h1 : p.1.val < j - 1 - r then .inr (.inl (⟨p.1.val, h1⟩, p.2))
  else if h2 : p.2.val < L then .inl ⟨p.2.val, h2⟩
  else .inr (.inr (.inr (.inl (.inl ⟨(⟨p.1.val, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩,
      ⟨n - 2 * r + p.2.val, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩),
    by obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def]; omega⟩))))

def fD (o : AdmissibleParameters n r j L) (p : TYd n r j) : I1 n r j L :=
  if h1 : p.1.1.val < j - 1 - r then .inr (.inr (.inl ⟨p.1, by
    have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))
  else .inr (.inr (.inr (.inl (.inr ⟨p.1, by
    have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))))

def fK (o : AdmissibleParameters n r j L) (p : TYk n r j) : TYk n r (j - 1) :=
  ⟨p.1, by have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩

def fZ (o : AdmissibleParameters n r j L) (p : Fin r × Fin (n - j - 1)) : Fin r × Fin (n - (j - 1) - 1) :=
  (p.1, ⟨p.2.val + 1, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩)
def fW (o : AdmissibleParameters n r j L) (t : Fin r) : Fin r × Fin (n - (j - 1) - 1) :=
  (t, ⟨0, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩)

def e21 (o : AdmissibleParameters n r j L) : I2 n r j → I1 n r j L
  | .inl (.inl p) => fX o p
  | .inl (.inr (.inl p)) => fD o p
  | .inl (.inr (.inr (.inl (.inl p)))) => .inr (.inr (.inr (.inl (.inl (fK o p)))))
  | .inl (.inr (.inr (.inl (.inr p)))) => .inr (.inr (.inr (.inl (.inr (fK o p)))))
  | .inl (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inr (.inr (.inl (fZ o p)))))
  | .inl (.inr (.inr (.inr (.inr p)))) => .inr (.inr (.inr (.inr (.inr (fZ o p)))))
  | .inr (.inl t) => .inr (.inr (.inr (.inr (.inl (fW o t)))))
  | .inr (.inr t) => .inr (.inr (.inr (.inr (.inr (fW o t)))))

def e12 (o : AdmissibleParameters n r j L) : I1 n r j L → I2 n r j
  | .inl c => .inl (.inl (⟨j - 1 - r, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩, ⟨c.val, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩))
  | .inr (.inl p) => .inl (.inl (⟨p.1.val, by omega⟩, p.2))
  | .inr (.inr (.inl p)) => .inl (.inr (.inl ⟨p.1, by
      have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))
  | .inr (.inr (.inr (.inl (.inl p)))) =>
      if h1 : p.1.1.val = j - 1 - r then .inl (.inl (⟨j - 1 - r, by obtain ⟨_, _, _, _, _⟩ := o; omega⟩,
        ⟨p.1.2.val - (n - 2 * r), by have := p.2; obtain ⟨_, _, _, _, _⟩ := o; omega⟩))
      else .inl (.inr (.inr (.inl (.inl ⟨p.1, by
        have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))))
  | .inr (.inr (.inr (.inl (.inr p)))) =>
      if h1 : p.1.1.val = j - 1 - r then .inl (.inr (.inl ⟨p.1, by
        have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))
      else .inl (.inr (.inr (.inl (.inr ⟨p.1, by
        have := p.2; obtain ⟨_, _, _, _, _⟩ := o; simp only [Fin.lt_def] at this ⊢; omega⟩))))
  | .inr (.inr (.inr (.inr (.inl p)))) =>
      if h1 : p.2.val = 0 then .inr (.inl p.1)
      else .inl (.inr (.inr (.inr (.inl (p.1, ⟨p.2.val - 1, by omega⟩)))))
  | .inr (.inr (.inr (.inr (.inr p)))) =>
      if h1 : p.2.val = 0 then .inr (.inr p.1)
      else .inl (.inr (.inr (.inr (.inr (p.1, ⟨p.2.val - 1, by omega⟩)))))

theorem indexMatching_right_inv (o : AdmissibleParameters n r j L) : ∀ i, e21 o (e12 o i) = i := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rintro (c | p | p | ((p | p) | (p | p)))
  · simp [e12, e21, fX]
  · have := p.1.isLt
    simp [e12, e21, fX]
  · have := p.2
    simp only [Fin.lt_def] at this
    simp only [e12, e21, fD]
    rw [dif_pos (by omega)]
  all_goals
    simp only [e12]
    split_ifs with h1
  all_goals simp only [e21, fX, fD, fK, fZ, fW]
  all_goals
    first
    | rfl
    | (have := p.2; simp only [Fin.lt_def] at this; split_ifs <;>
        first | omega | simp [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] <;> omega)
    | (simp [Prod.ext_iff, Fin.ext_iff]; omega)

theorem indexMatching_left_inv (o : AdmissibleParameters n r j L) : ∀ i, e12 o (e21 o i) = i := by
  obtain ⟨_, _, _, _, _⟩ := id o
  rintro ((p | p | ((p | p) | (p | p))) | (p | p))
  all_goals simp only [e21, fX, fD, fK, fZ, fW]
  all_goals try split_ifs
  all_goals simp only [e12]
  all_goals try split_ifs
  all_goals
    first
    | rfl
    | (exfalso; have := p.2; simp only [Fin.lt_def] at this; omega)
    | (have := p.1.isLt; simp [Prod.ext_iff, Fin.ext_iff]; omega)
    | (have := p.1.isLt; simp [Prod.ext_iff, Fin.ext_iff])
    | omega

def indexMatchingEquiv (o : AdmissibleParameters n r j L) : I2 n r j ≃ I1 n r j L := ⟨e21 o, e12 o, indexMatching_left_inv o, indexMatching_right_inv o⟩

def lv (n r j : ℕ) : I2 n r j → ℕ
  | .inl (.inl p) => if p.1.val < j - 1 - r then 1 else 1 + p.2.val
  | .inl (.inr (.inl p)) => if p.1.1.val < j - 1 - r then (if p.1.2.val + r < j then 0 else 1) else r + 1
  | _ => 0

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

def negatedCoordinateEquiv (n r j L : ℕ) : (I1 n r j L → Q.y.K) ≃ᵐ (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) :=
  (MeasurableEquiv.sumPiEquivProdPi _).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.neg _) (baseFieldCoordEquiv Q n r (j - 1)))

theorem measurePreserving_negatedCoordinateEquiv (n r j L : ℕ) : MeasurePreserving (negatedCoordinateEquiv Q n r j L) (Measure.pi fun _ => Q.Dy.dx)
    ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ n r (j - 1))) :=
  ((Measure.measurePreserving_neg _).prod (ArtinGaloisProofs.QuadraticExtensionCoordinates.measurePreserving_baseFieldCoordEquiv Q n r (j - 1))).comp
    (measurePreserving_sumPiEquivProdPi _)

variable (P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1))

theorem negatedCoordinateEquiv_symm_inl (c : Fin L) : (negatedCoordinateEquiv Q n r j L).symm P (.inl c) = -P.1 c := rfl
theorem negatedCoordinateEquiv_symm_inr (i : BaseFieldSectionIndex n r (j - 1)) : (negatedCoordinateEquiv Q n r j L).symm P (.inr i) = (baseFieldCoordEquiv Q n r (j - 1)).symm P.2 i := rfl

theorem coordinateEquiv_symm_inl (S : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i : BaseFieldSectionIndex n r j) :
    (baseFieldCoordProdEquiv Q n r j).symm S (.inl i) = (baseFieldCoordEquiv Q n r j).symm S.1 i := rfl
theorem coordinateEquiv_symm_inr_eq_re_im (S : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (t : Fin r) :
    (baseFieldCoordProdEquiv Q n r j).symm S (.inr (.inl t)) = re Q (S.2 t) ∧ (baseFieldCoordProdEquiv Q n r j).symm S (.inr (.inr t)) = im Q (S.2 t) :=
  ArtinGaloisProofs.QuadraticExtensionCoordinates.kE_symm_apply_eq_re_and_im Q _ S.2 t

end ArtinGaloisProofs.ThetaBlockAlgebra
