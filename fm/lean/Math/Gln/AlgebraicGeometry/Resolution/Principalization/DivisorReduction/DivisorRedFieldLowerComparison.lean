import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedInducedPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.FieldExtBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace DivisorRedStep

private theorem smooth_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem surjective_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comap_congr {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem map_comap_comap {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem map_comap_congr {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem boundaryEquiv_congr_right {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv A B) (hB : B = B') : MarkedTriple.BoundaryEquiv A B' :=
  hB ▸ h

private theorem isPullback_inducedHom_comp_structMap (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.baseChange K f).scheme.IdealSheafData)
    (hZ : Z = (T.boundary.get ⟨j, hj⟩).comap (baseChangeFieldProj T K f)) :
    IsPullback (inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩) Z hZ)
      (Z.subschemeι ≫ (T.baseChange K f).structMap)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
      (specMapField T.base K f) := by
  have h2 : IsPullback (baseChangeFieldProj T K f) ((T.baseChange K f).structMap) T.structMap
      (specMapField T.base K f) := IsPullback.of_hasPullback _ _
  exact (isPullback_inducedHom _ _ (baseChangeFieldProj T K f)
    (T.boundary.get ⟨j, hj⟩) Z hZ).paste_vert h2

theorem lowerTriple_baseChange_comparison (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData) (hjE : j < E'.length)
    (hget : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (baseChangeFieldProj T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChange K f).scheme.IdealSheafData)
    (E₀' : List (T.baseChange K f).scheme.IdealSheafData)
    (hI₀' : I₀' = I₀.comap (baseChangeFieldProj T K f))
    (hE₀' : MarkedTriple.BoundaryEquiv (List.take (E'.length - 1) (E₀'.eraseIdx j))
      (List.map (fun D => D.comap (baseChangeFieldProj T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((lowerTriple T j hj I₀ E₀).baseChange K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, hjE⟩).subscheme ⟶ ((lowerTriple T j hj I₀ E₀).baseChange K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      MarkedTriple.BoundaryEquiv E'' ((lowerTriple T j hj I₀ E₀).baseChange K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (lowerTriple T j hj I₀ E₀).structMap
            (specMapField (lowerTriple T j hj I₀ E₀).base K f) =
          lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
            (E'.get ⟨j, hjE⟩) hget ∧
      e ≫ (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').structMap =
          (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap ∧
      MarkedTriple.BoundaryEquiv
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.baseChange K f).subst (E'.get ⟨j, hjE⟩).subscheme
            ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
            (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.take (E'.length - 1) (E₀'.eraseIdx j)))).Valid →
          (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').Valid) ∧
      (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').dim =
        ((T.baseChange K f).subst (E'.get ⟨j, hjE⟩).subscheme
            ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
            (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.take (E'.length - 1) (E₀'.eraseIdx j)))).dim := by
  classical
  subst hI₀'
  have hsq : IsPullback
      (inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hget)
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
      (lowerTriple T j hj I₀ E₀).structMap
      (specMapField (lowerTriple T j hj I₀ E₀).base K f) :=
    isPullback_inducedHom_comp_structMap T j hj K f (E'.get ⟨j, hjE⟩) hget
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (lowerTriple T j hj I₀ E₀).structMap
        (specMapField (lowerTriple T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (lowerTriple T j hj I₀ E₀).structMap
        (specMapField (lowerTriple T j hj I₀ E₀).base K f))
      (lowerTriple T j hj I₀ E₀).structMap
      (specMapField (lowerTriple T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨ee, hfst, hsnd, hinv1, hinv2⟩ :
      ∃ ee : _ ≅ _,
        ee.hom ≫ CategoryTheory.Limits.pullback.fst (lowerTriple T j hj I₀ E₀).structMap
              (specMapField (lowerTriple T j hj I₀ E₀).base K f) =
            inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hget ∧
          ee.hom ≫ CategoryTheory.Limits.pullback.snd (lowerTriple T j hj I₀ E₀).structMap
              (specMapField (lowerTriple T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap ∧
          ee.inv ≫ inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hget =
            CategoryTheory.Limits.pullback.fst (lowerTriple T j hj I₀ E₀).structMap
              (specMapField (lowerTriple T j hj I₀ E₀).base K f) ∧
          ee.inv ≫ ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) =
            CategoryTheory.Limits.pullback.snd (lowerTriple T j hj I₀ E₀).structMap
              (specMapField (lowerTriple T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have hlbc : lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
        (E'.get ⟨j, hjE⟩) hget
      = inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, hjE⟩) hget := rfl
  have hbe := boundaryEquiv_comap_subschemeι (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hjE⟩) hget (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (E₀'.eraseIdx j)) hE₀'
  refine ⟨List.map (fun D : (E'.get ⟨j, hjE⟩).subscheme.IdealSheafData => D.comap ee.inv)
      (List.map (fun D : (T.baseChange K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hjE⟩).subschemeι) (List.take (E'.length - 1) (E₀'.eraseIdx j))),
      ee.hom, ?_, ?_, ?_, hfst.trans hlbc.symm, hsnd, ?_, ?_,
      schemeDim_congr_iso ee.symm⟩
  · exact smooth_of_isIso ee.hom
  · exact surjective_of_isIso ee.hom
  · exact boundaryEquiv_congr_right (MarkedTriple.BoundaryEquiv.comap ee.inv hbe)
      (((map_comap_comap ee.inv (inducedHom (baseChangeFieldProj T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hget) _).trans
          (map_comap_congr hinv1 _)).trans
        (MarkedTriple.baseChange_boundary (lowerTriple T j hj I₀ E₀) K f).symm)
  · exact boundaryEquiv_congr_right (MarkedTriple.BoundaryEquiv.refl _)
      (((map_comap_comap ee.hom ee.inv _).trans
          (map_comap_congr ee.hom_inv_id _)).trans (list_map_comap_id _ _)).symm
  · intro hS
    have hval := valid_of_iso_comap ee.symm
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
      ((I₀.comap (baseChangeFieldProj T K f)).comap (E'.get ⟨j, hjE⟩).subschemeι) T.mult
      (List.map (fun D : (T.baseChange K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hjE⟩).subschemeι) (List.take (E'.length - 1) (E₀'.eraseIdx j))) hS
    have hp : ee.symm.hom ≫ ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
        = ((lowerTriple T j hj I₀ E₀).baseChange K f).structMap := hinv2
    have s1 : (I₀.comap (baseChangeFieldProj T K f)).comap (E'.get ⟨j, hjE⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hget) :=
      (comap_inducedHom (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hjE⟩) hget I₀).symm
    have hI : ((I₀.comap (baseChangeFieldProj T K f)).comap
          (E'.get ⟨j, hjE⟩).subschemeι).comap ee.symm.hom
        = ((lowerTriple T j hj I₀ E₀).baseChange K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, hjE⟩).subscheme.IdealSheafData => J.comap ee.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ ee.symm.hom _).symm.trans
            (comap_congr hinv1 _)).trans
          (MarkedTriple.baseChange_ideal (lowerTriple T j hj I₀ E₀) K f).symm)
    exact valid_congr hp hI rfl rfl hval

end DivisorRedStep

end Hironaka
