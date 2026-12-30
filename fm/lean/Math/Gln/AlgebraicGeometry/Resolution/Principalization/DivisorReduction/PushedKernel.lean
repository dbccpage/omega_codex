import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem ker_ambientEmb_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (ambientEmb ι s hres hno descentField1 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (ambientTower ι s hres hno descentField1).isoZero.hom := by
  have h1 : ambientEmb ι s hres hno descentField1 0 = s.isoZero.hom ≫ ι :=
    ambientEmb_zero ι s hres hno descentField1
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (ambientTower ι s hres hno descentField1).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [ambientTower_isoZero]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem ker_ambientEmb_bdry_aux {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ hjt : j < ((ambientTower ι s hres hno descentField1).bdry E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (ambientEmb ι s hres hno descentField1 t) =
          ((ambientTower ι s hres hno descentField1).bdry E t).get ⟨j, hjt⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ hjt
      simp only [List.get_eq_getElem] at hE ⊢
      rw [ker_ambientEmb_zero]
      simp only [BlowupData.bdry_zero, List.getElem_map, hE]
  | succ n ih =>
      intro hn hjt
      have hn' : n < s.length := hn
      have hjn : j < ((ambientTower ι s hres hno descentField1).bdry E n).length := by
        rw [BlowupData.bdry_length]; omega
      rw [ker_ambientEmb_succ ι s hres hno descentField1 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, BlowupData.bdry_succ]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem ker_ambientEmb_eq_bdry_get {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (hjt : j < ((ambientTower ι s hres hno descentField1).bdry E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (ambientEmb ι s hres hno descentField1 t) =
      ((ambientTower ι s hres hno descentField1).bdry E t).get ⟨j, hjt⟩ :=
  ker_ambientEmb_bdry_aux ι s hres hno descentField1 E j hj hE t ht hjt

namespace DivisorRedStep

variable (hres : BlowupRestrictsToClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})

theorem ker_pushedEmb_zero_top (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (seqTop hres hno T j hj s hpr hmk).isoZero.hom := by
  have h0 := ker_ambientEmb_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem ker_pushedEmb_zero_pre (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (seqPre hres hno T j hj hb s hpr hmk).isoZero.hom).comap
        ((seqPre hres hno T j hj hb s hpr hmk).blowupMap 0) := by
  have h0 := ker_ambientEmb_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (seqPre hres hno T j hj hb s hpr hmk).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (seqPre hres hno T j hj hb s hpr hmk).blowupMap 0
      = (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr).isoZero.hom := by
    rw [MarkedBlowupData.toMarkedSeq_blowupMap, BlowupData.toMarkedData_map,
      BlowupData.prepend_map_zero]
    exact rfl
  rw [hA, hB]
  exact h0

theorem isSmoothDivisor_ker_pushedEmb_top (T : MarkedTriple.{u}) (hV : T.Valid)
    (_hob : T.OrderBounded) (_hbal : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length) (_hpre : preIdeal T j hj = ⊤)
    (_hlow : (lowerTop T j hj).Valid)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    IsSmoothDivisor ((seqTop hres hno T j hj s hpr hmk).stageMap t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t)) := by
  have hjt : j < ((ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr).bdry T.boundary t).length := by
    rw [BlowupData.bdry_length]; omega
  have htS : t ≤ (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length := by
    rw [MarkedBlowupData.ofMarkedSeq_length]; exact ht
  have hker : AlgebraicGeometry.Scheme.Hom.ker
      (ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t) =
      ((ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr).bdry T.boundary t).get
          ⟨j, hjt⟩ :=
    ker_ambientEmb_eq_bdry_get (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS hjt
  have hbd : (seqTop hres hno T j hj s hpr hmk).boundary t =
      (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr).bdry T.boundary t := by
    rw [MarkedBlowupData.toMarkedSeq_boundary, BlowupData.toMarkedData_boundary]
    exact rfl
  have hpl : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).length =
      s.toBlowupSeq.length := by
    have hh := ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr
    rw [MarkedBlowupData.ofMarkedSeq_length] at hh
    exact hh
  have htlen : t ≤ (seqTop hres hno T j hj s hpr hmk).toBlowupSeq.length := by
    rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length, hpl]
    exact ht
  have hsnc := MarkedBlowupSeq.seq_lemma7 effectiveCartierNoComponent hV
    (seqTop hres hno T j hj s hpr hmk) t htlen
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t) ∈
      (ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr).bdry T.boundary t := by
    rw [hker]
    exact List.getElem_mem _
  have key2 : AlgebraicGeometry.Scheme.Hom.ker
      (ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t) ∈
      (seqTop hres hno T j hj s hpr hmk).boundary t := by
    rw [hbd]
    exact key
  exact ((coordinates_lemma28 _ _).mp hsnc).1 _ key2

end DivisorRedStep

end Hironaka

end
