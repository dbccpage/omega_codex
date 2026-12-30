import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace Hironaka

namespace BlowupData

def prependObj {X : Scheme.{u}} (d : BlowupData X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def prependMap {X : Scheme.{u}} (d : BlowupData X) :
    (i : ℕ) → d.prependObj (i + 1) ⟶ d.prependObj i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def prependCenter {X : Scheme.{u}} (d : BlowupData X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.prependObj i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem isBlowup_prependMap {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (d : BlowupData X) (i : ℕ) (hi : i < d.length + 1) :
    IsBlowup (d.prependMap i) (d.prependCenter Z i) := by
  cases i with
  | zero =>
      have h := hZ.comp_iso d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.isBlowup n (by omega)

def prepend {X : Scheme.{u}} (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (d : BlowupData X) : BlowupData X where
  length := d.length + 1
  obj := d.prependObj
  map := d.prependMap
  isoZero := Iso.refl X
  center := d.prependCenter Z
  isBlowup := fun i hi => isBlowup_prependMap Z hZ d i hi

section Prepend

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z) (d : BlowupData X)

@[simp] theorem prepend_length : (prepend Z hZ d).length = d.length + 1 := rfl

@[simp] theorem prepend_obj_zero : (prepend Z hZ d).obj 0 = X := rfl

@[simp] theorem prepend_obj_succ (n : ℕ) : (prepend Z hZ d).obj (n + 1) = d.obj n := rfl

@[simp] theorem prepend_map_zero : (prepend Z hZ d).map 0 = d.isoZero.hom := rfl

@[simp] theorem prepend_map_succ (n : ℕ) : (prepend Z hZ d).map (n + 1) = d.map n := rfl

@[simp] theorem prepend_isoZero : (prepend Z hZ d).isoZero = Iso.refl X := rfl

@[simp] theorem prepend_center_zero : (prepend Z hZ d).center 0 = Z := rfl

@[simp] theorem prepend_center_succ (n : ℕ) : (prepend Z hZ d).center (n + 1) = d.center n := rfl

end Prepend

def ProperCenters {S : Scheme.{u}} (d : BlowupData S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end BlowupData

namespace DivisorRedStep

def preLocus (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}

noncomputable def preIdeal (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem preIdeal_eq_ker (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}) :
    preIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem preIdeal_eq_top (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}) :
    preIdeal T j hj = ⊤ := by
  exact dif_neg h

noncomputable def lowerTriple (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : MarkedTriple.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def descend (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme) : T.Seq :=
  if hdn : (lowerTriple T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (MarkedBlowupData.ofMarkedSeq
        (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData.ProperCenters then
      if hmk : (pre (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData
          hres hno hpr)).IsMarked T.structMap T.ideal T.mult T.boundary then
        ((pre (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData
            hres hno hpr)).toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq
      else emptyMarkedSeq T.structMap T.ideal T.mult T.boundary
    else emptyMarkedSeq T.structMap T.ideal T.mult T.boundary
  else emptyMarkedSeq T.structMap T.ideal T.mult T.boundary

theorem descend_eq_toMarkedSeq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (lowerTriple T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData.ProperCenters)
    (hmk : (pre (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData
        hres hno hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    descend hres hno T alg j hj I₀ E₀ pre =
      ((pre (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData
          hres hno hpr)).toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq := by
  have h1 : (lowerTriple T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos hmk))

theorem descend_eq_empty_of_not_dim (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme)
    (h : ¬ ((lowerTriple T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    descend hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  unfold descend
  exact dif_neg h

theorem descend_eq_empty_of_not_properCenters (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (lowerTriple T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData.ProperCenters) :
    descend hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  have hdn : (lowerTriple T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have hpr' : ¬ (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData.ProperCenters := hpr
  unfold descend
  rw [dif_pos hdn, dif_neg hpr']

theorem descend_eq_empty_of_not_isMarked (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupData T.scheme → BlowupData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (lowerTriple T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData.ProperCenters)
    (hmk : ¬ (pre (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdim)).toBlowupData
        hres hno hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    descend hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  have h1 : (lowerTriple T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg hmk))

noncomputable def step (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) : T.Seq :=
  if hj : j < T.boundary.length then
    if coSupport T.ideal T.mult = (∅ : Set ↥T.scheme) then
      emptyMarkedSeq T.structMap T.ideal T.mult T.boundary
    else
      if preIdeal T j hj = ⊤ then
        descend hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj) then
          descend hres hno T alg j hj
            (twist ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) ++
              [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)])
            (BlowupData.prepend (preIdeal T j hj) hb)
        else emptyMarkedSeq T.structMap T.ideal T.mult T.boundary
  else emptyMarkedSeq T.structMap T.ideal T.mult T.boundary

theorem step_eq_empty_of_le (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    step hres hno T alg j = emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  unfold step
  exact dif_neg hj

theorem step_eq_empty_of_coSupport_empty (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    step hres hno T alg j = emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  unfold step
  rw [dif_pos hj, if_pos hcs]

theorem step_eq_descend_of_eq_top (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZ : preIdeal T j hj = ⊤) :
    step hres hno T alg j =
      descend hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold step
  rw [dif_pos hj, if_neg hcs, if_pos hZ]

theorem step_eq_descend_of_isBlowup (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZ : preIdeal T j hj ≠ ⊤) (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj)) :
    step hres hno T alg j =
      descend hres hno T alg j hj
        (twist ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) ++
          [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)])
        (BlowupData.prepend (preIdeal T j hj) hb) := by
  unfold step
  rw [dif_pos hj, if_neg hcs, if_neg hZ, dif_pos hb]

theorem step_eq_empty_of_not_isBlowup (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZ : preIdeal T j hj ≠ ⊤) (hb : ¬ IsBlowup (𝟙 T.scheme) (preIdeal T j hj)) :
    step hres hno T alg j = emptyMarkedSeq T.structMap T.ideal T.mult T.boundary := by
  unfold step
  rw [dif_pos hj, if_neg hcs, if_neg hZ, dif_neg hb]

noncomputable def stepBody (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) : T.Seq :=
  step hres hno T alg j

theorem stepBody_eq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) :
    stepBody hres hno T alg j = step hres hno T alg j := rfl

end DivisorRedStep

end Hironaka
