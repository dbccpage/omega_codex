import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem divisorFamily_kollarRules_eq_step (hres : BlowupRestrictsToClosedSubscheme.{u})
    (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u}) :
    (kollarRules hres).divisorFamily L j T =
      DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j := by
  rw [AlgorithmRules.divisorFamily_apply]
  rfl

private theorem support_imageIdeal_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((imageIdeal f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [imageIdeal_eq, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem DivisorRedStep.step_structure (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u})
    [IsNoetherian T.scheme]
    (hV : T.Valid) (hj : j < T.boundary.length) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType)
    (hcs : coSupport T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (DivisorRedStep.preIdeal T j hj = ⊤ ∧
        ∃ hpr : (MarkedBlowupData.ofMarkedSeq
            (L (DivisorRedStep.lowerTop T j hj))).toBlowupData.ProperCenters,
          ∃ _hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
                (L (DivisorRedStep.lowerTop T j hj)) hpr).IsMarked
              T.structMap T.ideal T.mult T.boundary,
            ∀ hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
                (L (DivisorRedStep.lowerTop T j hj)) hpr).IsMarked
              T.structMap T.ideal T.mult T.boundary,
              DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j =
                ((DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                    (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
                    (L (DivisorRedStep.lowerTop T j hj)) hpr).toMarkedData
                  T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq) ∨
      (DivisorRedStep.preIdeal T j hj ≠ ⊤ ∧
        ∃ hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj),
          ∃ hpr : (MarkedBlowupData.ofMarkedSeq
              (L (DivisorRedStep.lowerPre T j hj))).toBlowupData.ProperCenters,
            ∃ _hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                  (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
                  (L (DivisorRedStep.lowerPre T j hj)) hpr)).IsMarked
                T.structMap T.ideal T.mult T.boundary,
              ∀ hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                  (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
                  (L (DivisorRedStep.lowerPre T j hj)) hpr)).IsMarked
                T.structMap T.ideal T.mult T.boundary,
                DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j =
                  ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                      (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                        (DivisorRedStep.lowerIdealPre T j hj)
                        (DivisorRedStep.lowerBdryPre T j hj)
                        (L (DivisorRedStep.lowerPre T j hj)) hpr)).toMarkedData
                    T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq) := by
  have hcsne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases hZ : DivisorRedStep.preIdeal T j hj = ⊤
  · have hvalid := hfacts.valid_lowerTop T hV hO hD j hj hZ
    have hpr : (MarkedBlowupData.ofMarkedSeq
        (L (DivisorRedStep.lowerTop T j hj))).toBlowupData.ProperCenters :=
      hfacts.properCenters (DivisorRedStep.lowerTop T j hj) hvalid hvalid.one_le_mult
        (L (DivisorRedStep.lowerTop T j hj))
    refine Or.inl ⟨hZ, hpr,
      hfacts.isMarked_pushedTop T hV hO hD j hj hZ hvalid
        (L (DivisorRedStep.lowerTop T j hj)) hpr, ?_⟩
    intro hmk
    exact DivisorRedStep.step_eq_toMarkedSeq_of_preIdeal_eq_top hres
      blowupOfNoetherianIsNoetherian T (fun S _ => L S) j hj hcs hZ
      ⟨hfacts.lowerTriple_dim_lt T hV hcsne j hj (DivisorRedStep.lowerIdealTop T)
        (DivisorRedStep.lowerBdryTop T), inferInstance⟩ hpr hmk
  · have hb := hfacts.isBlowup_id_preIdeal T hV j hj
    have hvalid := hfacts.valid_lowerPre T hV hO hD j hj hZ
    have hpr : (MarkedBlowupData.ofMarkedSeq
        (L (DivisorRedStep.lowerPre T j hj))).toBlowupData.ProperCenters :=
      hfacts.properCenters (DivisorRedStep.lowerPre T j hj) hvalid hvalid.one_le_mult
        (L (DivisorRedStep.lowerPre T j hj))
    refine Or.inr ⟨hZ, hb, hpr,
      hfacts.isMarked_pushedPre T hV hO hD j hj hZ hb hvalid
        (L (DivisorRedStep.lowerPre T j hj)) hpr, ?_⟩
    intro hmk
    exact DivisorRedStep.step_eq_toMarkedSeq_of_isBlowup hres
      blowupOfNoetherianIsNoetherian T (fun S _ => L S) j hj hcs hZ hb
      ⟨hfacts.lowerTriple_dim_lt T hV hcsne j hj (DivisorRedStep.lowerIdealPre T j hj)
        (DivisorRedStep.lowerBdryPre T j hj), inferInstance⟩ hpr hmk

theorem DivisorRedStep.step_center_nonempty (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i < (DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
        (fun S _ => L S) j).length,
      (((DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
          (fun S _ => L S) j).center i).support :
        Set ↥((DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
          (fun S _ => L S) j).obj i)).Nonempty := by
  have := DivisorRedStep.isNoetherian_scheme_of_valid T hV
  by_cases hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorRedStep.step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [emptyMarkedSeq_length] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have hcsne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases DivisorRedStep.step_structure hres hfacts L j T hV hj hO hD hcs with
      ⟨hZ, hpr, hmk, heq⟩ | ⟨hZ, hb, hpr, hmk, heq⟩
    · have hvalid := hfacts.valid_lowerTop T hV hO hD j hj hZ
      have hdlt : (DivisorRedStep.lowerTop T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcsne j hj
          (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)) hdim
      have hlen : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
          (L (DivisorRedStep.lowerTop T j hj)) hpr).length
          = (L (DivisorRedStep.lowerTop T j hj)).length := by
        have h := ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr
        calc (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
              (L (DivisorRedStep.lowerTop T j hj)) hpr).length
            = (MarkedBlowupData.ofMarkedSeq
                (L (DivisorRedStep.lowerTop T j hj))).toBlowupData.length := h
          _ = (L (DivisorRedStep.lowerTop T j hj)).length :=
              MarkedBlowupData.ofMarkedSeq_length _
      rw [heq hmk]
      intro i hi
      rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length, hlen] at hi
      have hcenter : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
            (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
            (L (DivisorRedStep.lowerTop T j hj)) hpr).center i
          = imageIdeal (ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
              (MarkedBlowupData.ofMarkedSeq
                (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
              hres blowupOfNoetherianIsNoetherian hpr i)
            ((L (DivisorRedStep.lowerTop T j hj)).center i) := by
        have h := ambientTower_center (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr i
        simp only [MarkedBlowupData.ofMarkedSeq_center] at h
        exact h
      simp only [MarkedBlowupData.toMarkedSeq_center, BlowupData.toMarkedData_center, hcenter]
      exact support_imageIdeal_nonempty _
        (isClosedImmersion_ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr i) _
        (hL.center_nonempty (DivisorRedStep.lowerTop T j hj) hvalid hdlt i hi)
    · have hvalid := hfacts.valid_lowerPre T hV hO hD j hj hZ
      have hdlt : (DivisorRedStep.lowerPre T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcsne j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)) hdim
      have hlen : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
          (L (DivisorRedStep.lowerPre T j hj)) hpr).length
          = (L (DivisorRedStep.lowerPre T j hj)).length := by
        have h := ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr
        calc (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
              (L (DivisorRedStep.lowerPre T j hj)) hpr).length
            = (MarkedBlowupData.ofMarkedSeq
                (L (DivisorRedStep.lowerPre T j hj))).toBlowupData.length := h
          _ = (L (DivisorRedStep.lowerPre T j hj)).length :=
              MarkedBlowupData.ofMarkedSeq_length _
      rw [heq hmk]
      intro i hi
      rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length,
        BlowupData.prepend_length, hlen] at hi
      simp only [MarkedBlowupData.toMarkedSeq_center, BlowupData.toMarkedData_center]
      cases i with
      | zero =>
        rw [BlowupData.prepend_center_zero]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact hZ ((Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr hE)
      | succ k =>
        rw [BlowupData.prepend_center_succ]
        have hk : k < (L (DivisorRedStep.lowerPre T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have hcenter : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
              (L (DivisorRedStep.lowerPre T j hj)) hpr).center k
            = imageIdeal (ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
                (MarkedBlowupData.ofMarkedSeq
                  (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
                hres blowupOfNoetherianIsNoetherian hpr k)
              ((L (DivisorRedStep.lowerPre T j hj)).center k) := by
          have h := ambientTower_center (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
            hres blowupOfNoetherianIsNoetherian hpr k
          simp only [MarkedBlowupData.ofMarkedSeq_center] at h
          exact h
        rw [hcenter]
        exact support_imageIdeal_nonempty _
          (isClosedImmersion_ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
            hres blowupOfNoetherianIsNoetherian hpr k) _
          (hL.center_nonempty (DivisorRedStep.lowerPre T j hj) hvalid hdlt k hk)

theorem DivisorRedStep.step_orderAt_le (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (_hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i ≤ (DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j).length,
      ∀ x : ↥((DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
          (fun S _ => L S) j).obj i),
        orderAt ((DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := DivisorRedStep.isNoetherian_scheme_of_valid T hV
  by_cases hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorRedStep.step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [emptyMarkedSeq_length] at hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    have hid : (emptyMarkedSeq T.structMap T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [MarkedBlowupSeq.ideal_zero]
      exact Scheme.IdealSheafData.comap_id _
    rw [hid]
    exact (T.orderBounded_iff.mp hO) x
  · rcases DivisorRedStep.step_structure hres hfacts L j T hV hj hO hD hcs with
      ⟨hZ, hpr, hmk, heq⟩ | ⟨hZ, hb, hpr, hmk, heq⟩
    · have hvalid := hfacts.valid_lowerTop T hV hO hD j hj hZ
      have hlen : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
          (L (DivisorRedStep.lowerTop T j hj)) hpr).length
          = (L (DivisorRedStep.lowerTop T j hj)).length := by
        have h := ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr
        calc (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)
              (L (DivisorRedStep.lowerTop T j hj)) hpr).length
            = (MarkedBlowupData.ofMarkedSeq
                (L (DivisorRedStep.lowerTop T j hj))).toBlowupData.length := h
          _ = (L (DivisorRedStep.lowerTop T j hj)).length :=
              MarkedBlowupData.ofMarkedSeq_length _
      rw [heq hmk]
      intro i hi x
      rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length, hlen] at hi
      simp only [MarkedBlowupData.toMarkedSeq_ideal, BlowupData.toMarkedData_ideal]
      exact hfacts.orderAt_ctrlIdeal_le_top T hV hO hD j hj hZ hvalid
        (L (DivisorRedStep.lowerTop T j hj)) hpr i hi x
    · have hvalid := hfacts.valid_lowerPre T hV hO hD j hj hZ
      have hlen : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
          (L (DivisorRedStep.lowerPre T j hj)) hpr).length
          = (L (DivisorRedStep.lowerPre T j hj)).length := by
        have h := ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr
        calc (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
              (L (DivisorRedStep.lowerPre T j hj)) hpr).length
            = (MarkedBlowupData.ofMarkedSeq
                (L (DivisorRedStep.lowerPre T j hj))).toBlowupData.length := h
          _ = (L (DivisorRedStep.lowerPre T j hj)).length :=
              MarkedBlowupData.ofMarkedSeq_length _
      rw [heq hmk]
      intro i hi x
      rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length,
        BlowupData.prepend_length, hlen] at hi
      simp only [MarkedBlowupData.toMarkedSeq_ideal, BlowupData.toMarkedData_ideal]
      exact hfacts.orderAt_ctrlIdeal_le_pre T hV hO hD j hj hZ hb hvalid
        (L (DivisorRedStep.lowerPre T j hj)) hpr i hi x

theorem divisorFamily_kollarRules_length_eq_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (n : ℕ) (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
    (_hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((kollarRules hres).divisorFamily L j T).length = 0 := by
  rw [divisorFamily_kollarRules_eq_step,
    DivisorRedStep.step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian T
      (fun S _ => L S) j hj hcs]
  exact emptyMarkedSeq_length T.structMap T.ideal T.mult T.boundary

theorem divisorFamily_kollarRules_center_nonempty (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i < ((kollarRules hres).divisorFamily L j T).length,
      ((((kollarRules hres).divisorFamily L j T).center i).support :
        Set ↥(((kollarRules hres).divisorFamily L j T).obj i)).Nonempty := by
  rw [divisorFamily_kollarRules_eq_step]
  exact DivisorRedStep.step_center_nonempty hres hfacts n L O hL j T hV hdim hO hD hj

theorem divisorFamily_kollarRules_orderAt_le (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i ≤ ((kollarRules hres).divisorFamily L j T).length,
      ∀ x : ↥(((kollarRules hres).divisorFamily L j T).obj i),
        orderAt (((kollarRules hres).divisorFamily L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [divisorFamily_kollarRules_eq_step]
  exact DivisorRedStep.step_orderAt_le hres hfacts n L j T hV hdim hO hD hj

end Hironaka

end
