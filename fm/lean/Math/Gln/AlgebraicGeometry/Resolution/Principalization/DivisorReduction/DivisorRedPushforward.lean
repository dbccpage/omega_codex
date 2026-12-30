import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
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

private theorem isPushforwardSeq_of_ofSeq {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : BlowupSeq S) (B' : BlowupSeq X)
    (h : IsPushforwardSeq ι (BlowupData.ofSeq B).toSeq B') : IsPushforwardSeq ι B B' := by
  unfold IsPushforwardSeq at h ⊢
  simp only [BlowupData.toSeq_blowupMap] at h
  exact h

private theorem heq_toBlowupSeq (L : Principalization.{u}) {A B : MarkedTriple.{u}} (h : A = B) :
    HEq ((L A).toBlowupSeq) ((L B).toBlowupSeq) := by
  subst h
  exact HEq.rfl

theorem isPushforwardSeq_of_length_eq_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (BS : BlowupSeq S) (B : BlowupSeq X)
    (hBS : BS.length = 0) (hB : B.length = 0) :
    IsPushforwardSeq ι BS B := by
  have key : ∀ i : ℕ, i ≤ BS.length → i = 0 := by
    intro i hi
    omega
  unfold IsPushforwardSeq
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg BS.obj (key i hi)) ≫ BS.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.obj (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem isPushforwardSeq_toBlowupSeq_of_ofMarkedSeq (T : MarkedTriple.{u}) (s : T.Seq)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : BlowupSeq Y)
    (h : IsPushforwardSeq ι (MarkedBlowupData.ofMarkedSeq s).toBlowupData.toSeq B) :
    IsPushforwardSeq ι s.toBlowupSeq B := by
  rw [MarkedBlowupData.ofMarkedSeq_toBlowupData] at h
  exact isPushforwardSeq_of_ofSeq ι s.toBlowupSeq B h

namespace DivisorRedStep

theorem comap_lowerIdealTop (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (him : T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (DivisorRedStep.lowerIdealTop T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold DivisorRedStep.lowerIdealTop
  rw [Scheme.IdealSheafData.comap_id, him]
  exact comap_pushforward_of_isClosedImmersion _ J

theorem map_comap_lowerBdryTop (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((DivisorRedStep.lowerBdryTop T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold DivisorRedStep.lowerBdryTop
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem lowerTop_eq_subst (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (him : T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    DivisorRedStep.lowerTop T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := DivisorRedStep.comap_lowerIdealTop T j hj J him
  have h2 := DivisorRedStep.map_comap_lowerBdryTop T j hj
  unfold DivisorRedStep.lowerTop DivisorRedStep.lowerTriple MarkedTriple.subst
  rw [h1, h2]

end DivisorRedStep

theorem isPushforwardSeq_divisorFamily_kollarRules (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap, T.DBalanced hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hVJ : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).Valid)
    (hdimJ : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (him : T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    IsPushforwardSeq (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toBlowupSeq
      ((kollarRules hres).divisorFamily L j T).toBlowupSeq := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorRedStep.isNoetherian_scheme_of_valid T hV
  by_cases hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ coSupport T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (mem_coSupport_one_iff T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have hItop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_eq_empty T.ideal).mpr hsupp
    have hJtop : J = ⊤ := by
      have h2 : (imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        comap_pushforward_of_isClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← him, hItop] at h2
      rw [← h2]
      simp
    have h0 : coSupport (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [coSupport_top_eq_empty]
    have hcsJ : coSupport
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [MarkedTriple.subst_ideal, MarkedTriple.subst_mult, hJtop, hm]
      exact h0
    refine isPushforwardSeq_of_length_eq_zero _ _ _ ?_ ?_
    · exact hL.trivial_of_coSupport_empty _ hVJ (lt_of_lt_of_le hdimJ hdim) hcsJ
    · exact divisorFamily_kollarRules_length_eq_zero hres n L j T hV hdim hO
        (hD hV.locallyOfFiniteType) hj hcs
  · have hpretop : DivisorRedStep.preIdeal T j hj = ⊤ :=
      hfacts.preIdeal_eq_top_of_imageIdeal T hV j hj J hm hVJ him
    rcases DivisorRedStep.step_structure hres hfacts L j T hV hj hO
        (hD hV.locallyOfFiniteType) hcs with
      ⟨-, hpr, hmk0, hstep⟩ | ⟨hne, -⟩
    · have hT : DivisorRedStep.lowerTop T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        DivisorRedStep.lowerTop_eq_subst T j hj J him
      have hHeq : HEq ((L (DivisorRedStep.lowerTop T j hj)).toBlowupSeq)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSeq) := heq_toBlowupSeq L hT
      have hE : (L (DivisorRedStep.lowerTop T j hj)).toBlowupSeq =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSeq := eq_of_heq hHeq
      rw [divisorFamily_kollarRules_eq_step, hstep hmk0, ← hE,
        BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @isPushforwardSeq_toBlowupSeq_of_ofMarkedSeq (DivisorRedStep.lowerTop T j hj)
        (L (DivisorRedStep.lowerTop T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (isPushforwardSeq_ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          hres blowupOfNoetherianIsNoetherian hpr)
    · exact absurd hpretop hne

end Hironaka

end
