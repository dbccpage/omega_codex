import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Saturation
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ChartDivisorBlowup
import Gln.AlgebraicGeometry.Resolution.Charts.HypersurfaceRestrict
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Charts.SNCRestrictMember
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DivisorLocal
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace DivisorRedStepBookkeeping

private theorem mem_closeds_compl {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem saturation_top_eq_top {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    saturation F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := totalTransform_le_strictTransform (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [strictTransform_eq_saturation, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem restrictIdeal_mul {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal (A * B) U = restrictIdeal A U * restrictIdeal B U :=
  Scheme.IdealSheafData.comap_mul_res A B U.ι

private theorem restrictIdeal_strictTransform_id {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal (strictTransform (𝟙 X) Z D) U =
      saturation (restrictIdeal Z U) (restrictIdeal D U) := by
  have h1 := restrictIdeal_strictTransform (𝟙 X) Z D U
  have h2 := strictTransform_comp_ι U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, strictTransform_eq_saturation, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem map_eq_self_of_getElem {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        map_eq_self_of_getElem g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem eraseIdx_map_eq {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        map_eq_self_of_getElem g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := eraseIdx_map_eq g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem strictTransform_comap_boundary_of_ne (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.isNoetherian
  rw [Scheme.IdealSheafData.comap_id]
  refine eq_of_locally_restrictIdeal_eq _ _ fun x => ?_
  by_cases hx : x ∈ (DivisorRedStep.preIdeal T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_etaleChart_preIdeal T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [restrictIdeal_strictTransform_id, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact saturation_top_eq_top _
    | some t =>
        have htb : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have hq1 : QuasiCompact
            (saturationMorphism (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          quasiCompact_saturationMorphism_of_isLocallyNoetherian _ _
        have hq2 := quasiCompact_saturationMorphism_restrict
          (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at hq2
        have := hq2
        rw [ht]
        exact c.saturation_coordIdeal_of_ne t b htb
  · refine ⟨(DivisorRedStep.preIdeal T j hj).support.compl,
      (mem_closeds_compl _ _).mpr hx, ?_⟩
    have hst := restrictIdeal_strictTransform_of_notMem_support (𝟙 T.scheme)
      (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨i, hi⟩)
      (DivisorRedStep.preIdeal T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (DivisorRedStep.preIdeal T j hj).support :=
          (mem_closeds_compl _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem isSmoothDivisor_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsSmoothDivisor T.structMap (DivisorRedStep.preIdeal T j hj) :=
  ⟨isEffectiveCartier_preIdeal T hV j hj, smooth_subschemeι_preIdeal_comp T hV j hj⟩

theorem strictTransform_mul_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        DivisorRedStep.preIdeal T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.isNoetherian
  rw [Scheme.IdealSheafData.comap_id]
  refine eq_of_locally_restrictIdeal_eq _ _ fun x => ?_
  by_cases hx : x ∈ (DivisorRedStep.preIdeal T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_etaleChart_preIdeal T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have hDj := hsome j hj b hab
    have hq1 : QuasiCompact
        (saturationMorphism (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      quasiCompact_saturationMorphism_of_isLocallyNoetherian _ _
    have hq2 := quasiCompact_saturationMorphism_restrict
      (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, hDj] at hq2
    have := hq2
    rw [restrictIdeal_mul, restrictIdeal_strictTransform_id, hZU, hDj,
      c.saturation_coordIdeal_self b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(DivisorRedStep.preIdeal T j hj).support.compl,
      (mem_closeds_compl _ _).mpr hx, ?_⟩
    have hZtop : restrictIdeal (DivisorRedStep.preIdeal T j hj)
        (DivisorRedStep.preIdeal T j hj).support.compl = ⊤ := by
      have h := restrictIdeal_exceptionalIdeal_of_notMem_support (𝟙 T.scheme)
        (DivisorRedStep.preIdeal T j hj) (DivisorRedStep.preIdeal T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (DivisorRedStep.preIdeal T j hj).support :=
            (mem_closeds_compl _ y).mp hy
          simpa using h')
      rwa [exceptionalIdeal_id] at h
    have hst := restrictIdeal_strictTransform_of_notMem_support (𝟙 T.scheme)
      (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨j, hj⟩)
      (DivisorRedStep.preIdeal T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (DivisorRedStep.preIdeal T j hj).support :=
          (mem_closeds_compl _ y).mp hy
        simpa using h')
    rw [restrictIdeal_mul, hst, Scheme.IdealSheafData.comap_id, hZtop,
      Scheme.IdealSheafData.mul_top]

theorem disjoint_support_strictTransform_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme)) := by
  have := hV.isNoetherian
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    exists_etaleChart_preIdeal T hV j hj x hx
  have hDj := hsome j hj b hab
  have hq1 : QuasiCompact
      (saturationMorphism (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    quasiCompact_saturationMorphism_of_isLocallyNoetherian _ _
  have hq2 := quasiCompact_saturationMorphism_restrict
    (DivisorRedStep.preIdeal T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, hDj] at hq2
  have := hq2
  have hres : restrictIdeal (strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [restrictIdeal_strictTransform_id, hZU, hDj]
    exact c.saturation_coordIdeal_self b
  exact not_mem_support_of_restrictIdeal_eq_top _ U hres x hxU

theorem take_eraseIdx_lowerBdryPre (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((DivisorRedStep.lowerBdryPre T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)) =
      T.boundary.map (fun D =>
        strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := eraseIdx_map_eq
    (fun D : T.scheme.IdealSheafData =>
      strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => strictTransform_comap_boundary_of_ne T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (strictTransform (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))) ++
      [exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem divisorReduction_lemma15 (T : MarkedTriple.{u}) (hV : T.Valid)
    (j : ℕ) (hj : j < T.boundary.length) :
    CoordinatesDef2 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
      ((((DivisorRedStep.lowerBdryPre T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [take_eraseIdx_lowerBdryPre T hV j hj]
  exact charts_lemma6 T.structMap T.boundary hV.snc j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end DivisorRedStepBookkeeping

end Hironaka

end
