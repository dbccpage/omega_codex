import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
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

namespace DivisorRedStep

noncomputable abbrev lowerIdealTop (T : MarkedTriple.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev lowerBdryTop (T : MarkedTriple.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem lowerBdryTop_eq (T : MarkedTriple.{u}) : lowerBdryTop T = T.boundary := by
  simp [lowerBdryTop]

noncomputable abbrev lowerIdealPre (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  twist ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)) T.mult

noncomputable abbrev lowerBdryPre (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) ++
    [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)]

noncomputable def pushBlock (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (lowerTriple T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData.ProperCenters) :
    BlowupData T.scheme :=
  letI := hdn.2
  ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj I₀ E₀) hdn.1)).toBlowupData
    hres hno hpr

theorem preIdeal_eq_ker_of_isOpen (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}) :
    preIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  preIdeal_eq_ker T j hj h

theorem preIdeal_eq_top_of_not_isOpen (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}) :
    preIdeal T j hj = ⊤ :=
  preIdeal_eq_top T j hj h

theorem step_eq_toMarkedSeq_of_preIdeal_eq_top (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZ : preIdeal T j hj = ⊤)
    (hdn : (lowerTriple T j hj (lowerIdealTop T) (lowerBdryTop T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupData.ofMarkedSeq (alg (lowerTriple T j hj (lowerIdealTop T)
      (lowerBdryTop T)) hdn.1)).toBlowupData.ProperCenters)
    (hmk : (pushBlock hres hno T alg j hj (lowerIdealTop T) (lowerBdryTop T) hdn hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    step hres hno T alg j =
      ((pushBlock hres hno T alg j hj (lowerIdealTop T) (lowerBdryTop T) hdn hpr).toMarkedData
        T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq := by
  have := hdn.2
  refine (step_eq_descend_of_eq_top hres hno T alg j hj hcs hZ).trans ?_
  exact descend_eq_toMarkedSeq hres hno T alg j hj (lowerIdealTop T) (lowerBdryTop T) id
    hdn.1 hpr hmk

theorem step_eq_toMarkedSeq_of_isBlowup (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    (alg : ∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZ : preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (hdn : (lowerTriple T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupData.ofMarkedSeq
      (alg (lowerTriple T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj))
        hdn.1)).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushBlock hres hno T alg j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
          hdn hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    step hres hno T alg j =
      ((BlowupData.prepend (preIdeal T j hj) hb
          (pushBlock hres hno T alg j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
            hdn hpr)).toMarkedData
        T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq := by
  have := hdn.2
  refine (step_eq_descend_of_isBlowup hres hno T alg j hj hcs hZ hb).trans ?_
  exact descend_eq_toMarkedSeq hres hno T alg j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
    (BlowupData.prepend (preIdeal T j hj) hb) hdn.1 hpr hmk

end DivisorRedStep

end Hironaka
