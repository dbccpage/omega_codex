import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem map_comap_id (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem get_eq_comap_id {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem eq_comap_id_of_eq {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem boundaryEquiv_map_id {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv A B) :
    MarkedTriple.BoundaryEquiv A (B.map fun D => D.comap (𝟙 X)) := by
  rw [map_comap_id]; exact h

private theorem get_append_cons_middle {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem eraseIdx_append_cons_middle {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem blowupSeq_equiv_of_isStrictPullbackSeq_id {X : Scheme.{u}} (A B : BlowupSeq X)
    (h : IsStrictPullbackSeq (𝟙 X) A B) : A.Equiv B := by
  unfold IsStrictPullbackSeq at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold BlowupSeq.Equiv
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace DivisorRedStep

theorem preIdeal_withBoundary_congr (T : MarkedTriple.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    preIdeal (T.withBoundary L₁) j₁ hj₁ = preIdeal (T.withBoundary L₂) j₂ hj₂ := by
  rw [preIdeal_eq_orderComponentsIdeal (T.withBoundary L₁) j₁ hj₁,
    preIdeal_eq_orderComponentsIdeal (T.withBoundary L₂) j₂ hj₂]
  show orderComponentsIdeal T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = orderComponentsIdeal T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure ShiftFacts : Prop where
  smooth_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  lowerIdealPre_shift :
    ∀ (T : MarkedTriple.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      lowerIdealPre (T.withBoundary L₂) j₂ hj₂ = lowerIdealPre (T.withBoundary L₁) j₁ hj₁
  lowerBdryPre_shift :
    ∀ (T : MarkedTriple.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      MarkedTriple.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      MarkedTriple.BoundaryEquiv
        (List.take (L₂.length - 1) ((lowerBdryPre (T.withBoundary L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((lowerBdryPre (T.withBoundary L₁) j₁ hj₁).eraseIdx j₁))

private theorem isStrictPullbackSeq_lowerTriple_core (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (S : MarkedTriple.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (lowerTriple S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (lowerTriple S j hj I₀ E₀).structMap = D'.subschemeι ≫ S.structMap)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (hid : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (hBE : MarkedTriple.BoundaryEquiv
      (List.map (fun Dd => Dd.comap ψ)
        (List.map (fun Dd => Dd.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun Dd => Dd.comap D'.subschemeι) F))
    (hV₁ : (lowerTriple S j hj I₀ E₀).Valid)
    (hd₁ : (lowerTriple S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structMap) (I₀'.comap D'.subschemeι)
      (List.map (fun Dd => Dd.comap D'.subschemeι) F)).Valid)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structMap) (I₀'.comap D'.subschemeι)
      (List.map (fun Dd => Dd.comap D'.subschemeι) F)).dim < n) :
    IsStrictPullbackSeq ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.structMap) (I₀'.comap D'.subschemeι)
        (List.map (fun Dd => Dd.comap D'.subschemeι) F))).toBlowupSeq
      (L (lowerTriple S j hj I₀ E₀)).toBlowupSeq := by
  rw [← hid] at hV₂ hd₂ ⊢
  have hBE' : MarkedTriple.BoundaryEquiv
      ((lowerTriple S j hj I₀ E₀).pullbackAlong D'.subscheme
        (D'.subschemeι ≫ S.structMap) ψ).boundary
      (List.map (fun Dd => Dd.comap D'.subschemeι) F) := hBE
  have hVp : (((lowerTriple S j hj I₀ E₀).pullbackAlong D'.subscheme
      (D'.subschemeι ≫ S.structMap) ψ).withBoundary
      (List.map (fun Dd => Dd.comap D'.subschemeι) F)).Valid := hV₂
  have hdp : (((lowerTriple S j hj I₀ E₀).pullbackAlong D'.subscheme
      (D'.subschemeι ≫ S.structMap) ψ).withBoundary
      (List.map (fun Dd => Dd.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.smooth_pullback_strict (lowerTriple S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.structMap) ψ hq (List.map (fun Dd => Dd.comap D'.subschemeι) F)
    hBE' hVp hdp

theorem isStrictPullbackSeq_lowerTriple_shift
    (hbc : BaseChangeFacts.{u}) (hsh : ShiftFacts.{u})
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (T : MarkedTriple.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (E₀' : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : MarkedTriple.BoundaryEquiv
      (List.take (L₂.length - 1) (E₀'.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (lowerTriple (T.withBoundary L₁) j₁ hj₁ I₀ E₀).Valid)
    (hd₁ : (lowerTriple (T.withBoundary L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (lowerTriple (T.withBoundary L₂) j₂ hj₂ I₀' E₀').Valid)
    (hd₂ : (lowerTriple (T.withBoundary L₂) j₂ hj₂ I₀' E₀').dim < n) :
    IsStrictPullbackSeq
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (lowerTriple (T.withBoundary L₂) j₂ hj₂ I₀' E₀')).toBlowupSeq
      (L (lowerTriple (T.withBoundary L₁) j₁ hj₁ I₀ E₀)).toBlowupSeq := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have hsmid : AlgebraicGeometry.Smooth (𝟙 T.scheme) := hsh.smooth_id T.scheme
  have hsuid : AlgebraicGeometry.Surjective (𝟙 T.scheme) := hsh.surjective_id T.scheme
  have hsq := isPullback_lowerBaseChange hbc (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have hsmo : AlgebraicGeometry.Smooth
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.smooth_of_isPullback T.scheme T.scheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip hsmid
  have hsur : AlgebraicGeometry.Surjective
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @surjective_of_isPullback T.scheme T.scheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsuid hsq.flip
  have hw : (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.withBoundary L₁).structMap
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.withBoundary L₁).structMap :=
    congrArg (fun f => f ≫ (T.withBoundary L₁).structMap) hw
  have hq : (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (lowerTriple (T.withBoundary L₁) j₁ hj₁ I₀ E₀).structMap
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.withBoundary L₁).structMap :=
    (Category.assoc _ _ _).symm.trans h2
  refine @isStrictPullbackSeq_lowerTriple_core n L O hL (T.withBoundary L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) hsmo hsur hq I₀'
    (List.take (L₂.length - 1) (E₀'.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact comap_inducedHom (𝟙 T.scheme) ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (boundaryEquiv_comap_subschemeι (𝟙 T.scheme)
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (E₀'.eraseIdx j₂)) hE).symm

theorem isStrictPullbackSeq_shift_lowerTop
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (hbc : BaseChangeFacts.{u}) (hsh : ShiftFacts.{u})
    (T : MarkedTriple.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBE : MarkedTriple.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid)
    (hdim₁ : (T.withBoundary L₁).dim ≤ n)
    (hO₁ : (T.withBoundary L₁).OrderBounded)
    (hDB₁ : (T.withBoundary L₁).DBalanced hV₁.locallyOfFiniteType)
    (hcs₁ : (coSupport (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).Valid)
    (hdim₂ : (T.withBoundary L₂).dim ≤ n)
    (hO₂ : (T.withBoundary L₂).OrderBounded)
    (hDB₂ : (T.withBoundary L₂).DBalanced hV₂.locallyOfFiniteType)
    (hcs₂ : (coSupport (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hZ : preIdeal (T.withBoundary L₁) j₁ hj₁ = ⊤) :
    IsStrictPullbackSeq
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ (lowerIdealTop (T.withBoundary L₁))
        (lowerBdryTop (T.withBoundary L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (lowerTop (T.withBoundary L₂) j₂ hj₂)).toBlowupSeq
      (L (lowerTop (T.withBoundary L₁) j₁ hj₁)).toBlowupSeq := by
  have hZ₂ : preIdeal (T.withBoundary L₂) j₂ hj₂ = ⊤ := by
    rw [← preIdeal_withBoundary_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact hZ
  have hlen₁ : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have hlen₂ : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← hlen₁]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← hlen₂]; simp
  have hI : lowerIdealTop (T.withBoundary L₂)
      = (lowerIdealTop (T.withBoundary L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : MarkedTriple.BoundaryEquiv
      (List.take (L₂.length - 1) ((lowerBdryTop (T.withBoundary L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((lowerBdryTop (T.withBoundary L₁)).eraseIdx j₁))) := by
    rw [lowerBdryTop_eq (T.withBoundary L₂), lowerBdryTop_eq (T.withBoundary L₁)]
    show MarkedTriple.BoundaryEquiv (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, map_comap_id]
    exact hBE
  have hVa : (lowerTop (T.withBoundary L₁) j₁ hj₁).Valid :=
    hfacts.valid_lowerTop (T.withBoundary L₁) hV₁ hO₁ hDB₁ j₁ hj₁ hZ
  have hVb : (lowerTop (T.withBoundary L₂) j₂ hj₂).Valid :=
    hfacts.valid_lowerTop (T.withBoundary L₂) hV₂ hO₂ hDB₂ j₂ hj₂ hZ₂
  have hda : (lowerTop (T.withBoundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₁) hV₁ hcs₁ j₁ hj₁
      (lowerIdealTop (T.withBoundary L₁)) (lowerBdryTop (T.withBoundary L₁))) hdim₁
  have hdb : (lowerTop (T.withBoundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₂) hV₂ hcs₂ j₂ hj₂
      (lowerIdealTop (T.withBoundary L₂)) (lowerBdryTop (T.withBoundary L₂))) hdim₂
  exact isStrictPullbackSeq_lowerTriple_shift hbc hsh n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (lowerIdealTop (T.withBoundary L₁)) (lowerBdryTop (T.withBoundary L₁))
    (lowerIdealTop (T.withBoundary L₂)) (lowerBdryTop (T.withBoundary L₂))
    hI hE hVa hda hVb hdb

theorem isStrictPullbackSeq_shift_lowerPre
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (hbc : BaseChangeFacts.{u}) (hsh : ShiftFacts.{u})
    (T : MarkedTriple.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBE : MarkedTriple.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid)
    (hdim₁ : (T.withBoundary L₁).dim ≤ n)
    (hO₁ : (T.withBoundary L₁).OrderBounded)
    (hDB₁ : (T.withBoundary L₁).DBalanced hV₁.locallyOfFiniteType)
    (hcs₁ : (coSupport (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).Valid)
    (hdim₂ : (T.withBoundary L₂).dim ≤ n)
    (hO₂ : (T.withBoundary L₂).OrderBounded)
    (hDB₂ : (T.withBoundary L₂).DBalanced hV₂.locallyOfFiniteType)
    (hcs₂ : (coSupport (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hZ : preIdeal (T.withBoundary L₁) j₁ hj₁ ≠ ⊤) :
    IsStrictPullbackSeq
      (lowerBaseChange (T.withBoundary L₁) j₁ hj₁ (lowerIdealPre (T.withBoundary L₁) j₁ hj₁)
        (lowerBdryPre (T.withBoundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (lowerPre (T.withBoundary L₂) j₂ hj₂)).toBlowupSeq
      (L (lowerPre (T.withBoundary L₁) j₁ hj₁)).toBlowupSeq := by
  have hZ₂ : preIdeal (T.withBoundary L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← preIdeal_withBoundary_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact hZ
  have hI := eq_comap_id_of_eq (hsh.lowerIdealPre_shift T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := boundaryEquiv_map_id (hsh.lowerBdryPre_shift T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE)
  have hVa : (lowerPre (T.withBoundary L₁) j₁ hj₁).Valid :=
    hfacts.valid_lowerPre (T.withBoundary L₁) hV₁ hO₁ hDB₁ j₁ hj₁ hZ
  have hVb : (lowerPre (T.withBoundary L₂) j₂ hj₂).Valid :=
    hfacts.valid_lowerPre (T.withBoundary L₂) hV₂ hO₂ hDB₂ j₂ hj₂ hZ₂
  have hda : (lowerPre (T.withBoundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₁) hV₁ hcs₁ j₁ hj₁
      (lowerIdealPre (T.withBoundary L₁) j₁ hj₁)
      (lowerBdryPre (T.withBoundary L₁) j₁ hj₁)) hdim₁
  have hdb : (lowerPre (T.withBoundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₂) hV₂ hcs₂ j₂ hj₂
      (lowerIdealPre (T.withBoundary L₂) j₂ hj₂)
      (lowerBdryPre (T.withBoundary L₂) j₂ hj₂)) hdim₂
  exact isStrictPullbackSeq_lowerTriple_shift hbc hsh n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (lowerIdealPre (T.withBoundary L₁) j₁ hj₁) (lowerBdryPre (T.withBoundary L₁) j₁ hj₁)
    (lowerIdealPre (T.withBoundary L₂) j₂ hj₂) (lowerBdryPre (T.withBoundary L₂) j₂ hj₂)
    hI hE hVa hda hVb hdb

structure StrictShiftFacts (hres : BlowupRestrictsToClosedSubscheme.{u}) (n : ℕ)
    (L : Principalization.{u}) : Prop where
  isStrictPullbackSeq_divisorFamily :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      MarkedTriple.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.withBoundary L₁).Valid → (T.withBoundary L₂).Valid →
      IsStrictPullbackSeq (𝟙 T.scheme)
        (((kollarRules hres).divisorFamily L j₂ (T.withBoundary L₂)).toBlowupSeq)
        (((kollarRules hres).divisorFamily L j₁ (T.withBoundary L₁)).toBlowupSeq)

theorem isDivisorShiftSpec_divisorFamily (hres : BlowupRestrictsToClosedSubscheme.{u}) (n : ℕ)
    (L : Principalization.{u}) (hsh : StrictShiftFacts hres n L) :
    IsDivisorShiftSpec (fun d => d ≤ n) fun j => (kollarRules hres).divisorFamily L j := by
  refine ⟨?_⟩
  intro T hdim hO hft hDB E₁ E₂ E₁' E₂' D hBE1 hBE2 hV1 hV2
  have hlen1 : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have hlen2 : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have hget : (E₁' ++ D :: E₂').get ⟨E₁'.length, hlen2⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, hlen1⟩ := by
    rw [get_append_cons_middle, get_append_cons_middle]
  have hbe : MarkedTriple.BoundaryEquiv ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [eraseIdx_append_cons_middle, eraseIdx_append_cons_middle]
    exact hBE1.append hBE2
  have hmain := hsh.isStrictPullbackSeq_divisorFamily (T.withBoundary (E₁' ++ D :: E₂')) hV2
    hdim hO hDB (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length hlen2 E₁.length hlen1
    hget hbe hV2 hV1
  exact blowupSeq_equiv_of_isStrictPullbackSeq_id _ _ hmain

end DivisorRedStep

end Hironaka

end
