import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackComparisonData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.PullbackDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrivialMarks
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StepTwoTrim

section Lists

variable {Y : Scheme.{u}}

theorem boundaryEquiv_refl (L : List Y.IdealSheafData) : MarkedTriple.BoundaryEquiv L L :=
  MarkedTriple.BoundaryEquiv.refl L

theorem boundaryEquiv_symm {L L' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') : MarkedTriple.BoundaryEquiv L' L :=
  h.symm

theorem boundaryEquiv_nontrivialPart (L : List Y.IdealSheafData) :
    MarkedTriple.BoundaryEquiv (MarkedTriple.nontrivialPart L) L := by
  rw [MarkedTriple.boundaryEquiv_iff]
  induction L with
  | nil => simp [MarkedTriple.nontrivialPart]
  | cons D L _ih =>
    by_cases h : D = ⊤
    · simp [MarkedTriple.nontrivialPart, h]
    · simp [MarkedTriple.nontrivialPart, h]

theorem boundaryEquiv_append {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : MarkedTriple.BoundaryEquiv L₁ L₁')
    (h₂ : MarkedTriple.BoundaryEquiv L₂ L₂') :
    MarkedTriple.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.append h₂

theorem boundaryEquiv_cons {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') :
    MarkedTriple.BoundaryEquiv (D :: L) (D :: L') :=
  boundaryEquiv_append (boundaryEquiv_refl [D]) h

theorem boundaryEquiv_cancel_left {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : MarkedTriple.BoundaryEquiv L₁ L₁') :
    MarkedTriple.BoundaryEquiv L₂ L₂' := by
  rw [MarkedTriple.boundaryEquiv_iff] at h h₁ ⊢
  rw [MarkedTriple.nontrivialPart_append, MarkedTriple.nontrivialPart_append, h₁] at h
  exact List.append_cancel_left h

theorem boundaryEquiv_top_singleton :
    MarkedTriple.BoundaryEquiv [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [MarkedTriple.boundaryEquiv_iff]
  simp [MarkedTriple.nontrivialPart]

private theorem nontrivialPart_top_singleton {Z : Scheme.{u}} :
    MarkedTriple.nontrivialPart [(⊤ : Z.IdealSheafData)] = [] := by
  simp [MarkedTriple.nontrivialPart]

theorem boundaryEquiv_append_top {L L' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') :
    MarkedTriple.BoundaryEquiv (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [MarkedTriple.boundaryEquiv_iff] at h ⊢
  rw [MarkedTriple.nontrivialPart_append, h, nontrivialPart_top_singleton, List.append_nil]

end Lists

@[reducible] noncomputable def trimTriple (S : MarkedTriple.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : MarkedTriple.{u} :=
  @MarkedTriple.mk S.base S.instField X' (q ≫ S.structMap) (S.ideal.comap q) S.mult
    (MarkedTriple.nontrivialPart (S.boundary.map fun D => D.comap q))

section Splitting

theorem topBoundary_eq_append (R : MarkedTriple.{u})
    (t : MarkedBlowupData R.structMap R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.transport t.length) ++
        t.bdry ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← MarkedBlowupData.bdry_eq t t.length le_rfl, ← BlowupData.bdry_append,
    List.append_nil]

theorem le_length_topBoundary (R : MarkedTriple.{u})
    (t : MarkedBlowupData R.structMap R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.bdry R.boundary t.length = t.boundary t.length :=
    MarkedBlowupData.bdry_eq t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact BlowupData.bdry_length _ _ _
  omega

theorem topBoundary_getElem (R : MarkedTriple.{u})
    (t : MarkedBlowupData R.structMap R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (le_length_topBoundary R t)) =
      t.transport t.length (R.boundary[i]'hi) := by
  have hmap : i < (R.boundary.map (t.transport t.length)).length := by
    simpa using hi
  have h := topBoundary_eq_append R t
  rw [List.getElem_of_eq h, List.getElem_append_left hmap, List.getElem_map]

theorem topBoundary_drop (R : MarkedTriple.{u})
    (t : MarkedBlowupData R.structMap R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.bdry ([] : List R.scheme.IdealSheafData) t.length := by
  rw [topBoundary_eq_append R t]
  exact List.drop_left' (by simp)

theorem topBoundary_take (R : MarkedTriple.{u})
    (t : MarkedBlowupData R.structMap R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.transport t.length) := by
  rw [topBoundary_eq_append R t]
  simp

end Splitting

section Count

noncomputable def survCount (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (MarkedTriple.nontrivialPart ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem survCount_zero (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    survCount S q 0 = 0 := by
  simp [survCount, MarkedTriple.nontrivialPart]

theorem survCount_succ_of_eq_top (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hdead : (S.boundary[i]'hi).comap q = ⊤) :
    survCount S q (i + 1) = survCount S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have htake : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold survCount
  rw [htake]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [MarkedTriple.nontrivialPart_append, hdead, nontrivialPart_top_singleton, List.append_nil]

private theorem nontrivialPart_singleton_of_ne_top {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : MarkedTriple.nontrivialPart [D] = [D] := by
  simp [MarkedTriple.nontrivialPart, h]

theorem survCount_succ_of_ne_top (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hlive : (S.boundary[i]'hi).comap q ≠ ⊤) :
    survCount S q (i + 1) = survCount S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have htake : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold survCount
  rw [htake]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [MarkedTriple.nontrivialPart_append, nontrivialPart_singleton_of_ne_top _ hlive,
    List.length_append]
  simp

theorem survCount_length (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    survCount S q S.boundary.length = (trimTriple S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (MarkedTriple.nontrivialPart ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (trimTriple S q).boundary.length
  rw [h]

theorem survCount_lt (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hlive : (S.boundary[i]'hi).comap q ≠ ⊤) :
    survCount S q i < (trimTriple S q).boundary.length := by
  have hsucc := survCount_succ_of_ne_top S q i hi hlive
  have hmap : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (trimTriple S q).boundary.length =
      (MarkedTriple.nontrivialPart ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (MarkedTriple.nontrivialPart
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (MarkedTriple.nontrivialPart (S.boundary.map fun D => D.comap q)).length = _
    rw [hmap, MarkedTriple.nontrivialPart_append, List.length_append]
  have hdef : survCount S q (i + 1) =
      (MarkedTriple.nontrivialPart ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem getElem_eq_getElem_of_eq.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem getElem_append_cons_length.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem nontrivialPart_cons_of_ne_top {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    MarkedTriple.nontrivialPart (D :: L) = D :: MarkedTriple.nontrivialPart L := by
  have h : MarkedTriple.nontrivialPart ([D] ++ L)
      = MarkedTriple.nontrivialPart [D] ++ MarkedTriple.nontrivialPart L := by
    rw [MarkedTriple.nontrivialPart_append]
  rw [nontrivialPart_singleton_of_ne_top D hD] at h
  simpa using h

theorem trim_boundary_getElem (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hlive : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (trimTriple S q).boundary[survCount S q i]'(survCount_lt S q i hi hlive) =
      (S.boundary[i]'hi).comap q := by
  have hdrop : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← hdrop, List.take_append_drop]
  have hmapeq : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have hntp : MarkedTriple.nontrivialPart (S.boundary.map (fun D => D.comap q))
      = MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            MarkedTriple.nontrivialPart ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [hmapeq, MarkedTriple.nontrivialPart_append, nontrivialPart_cons_of_ne_top _ hlive]
  have hlt : (MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))).length
      < (MarkedTriple.nontrivialPart (S.boundary.map (fun D => D.comap q))).length := by
    rw [hntp, List.length_append, List.length_cons]
    omega
  have hbound :
      (MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))).length
      < (MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            MarkedTriple.nontrivialPart
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have htb : (trimTriple S q).boundary
      = MarkedTriple.nontrivialPart (S.boundary.map (fun D => D.comap q)) := rfl
  have hsc : survCount S q i
      = (MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (MarkedTriple.nontrivialPart (S.boundary.map (fun D => D.comap q)))[
        (MarkedTriple.nontrivialPart ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (getElem_eq_getElem_of_eq _ _ _ _ hntp rfl hlt hbound).trans
      (getElem_append_cons_length _ _ _ hbound)
  exact (getElem_eq_getElem_of_eq _ _ _ _ htb hsc (survCount_lt S q i hi hlive) hlt).trans main

end Count

section Comparison

variable (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
  (s' : MarkedBlowupData (trimTriple S q).structMap (trimTriple S q).ideal
      (trimTriple S q).mult (trimTriple S q).boundary)
  (D : PullbackComparison q s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)

theorem topMap_comp_proj :
    D.topMap ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.topMap_isPullback.w
  have e1 : s.toMarkedSeq.toBlowupSeq.structMap s.toMarkedSeq.toBlowupSeq.length
      = s.proj s.length := structMap_toMarkedSeq_eq_proj s _
  have e2 : s'.toMarkedSeq.toBlowupSeq.structMap s'.toMarkedSeq.toBlowupSeq.length
      = s'.proj s'.length := structMap_toMarkedSeq_eq_proj s' _
  rw [e1, e2] at h
  exact h

theorem topMap_comp_structMap :
    D.topMap ≫ (s.proj s.length ≫ S.structMap) =
      s'.proj s'.length ≫ (q ≫ S.structMap) := by
  have h := topMap_comp_proj S q s s' D
  have h2 : (D.topMap ≫ s.proj s.length) ≫ S.structMap
      = (s'.proj s'.length ≫ q) ≫ S.structMap :=
    congrArg (fun f => CategoryStruct.comp f S.structMap) h
  exact (Category.assoc D.topMap (s.proj s.length) S.structMap).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.structMap))

theorem topMap_ideal_boundary [AlgebraicGeometry.Smooth q] (_hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid) :
    s'.ideal s'.length = (s.ideal s.length).comap D.topMap ∧
      MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.topMap) := by
  have hflatq : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s.toMarkedSeq i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV' s'.toMarkedSeq j hj
  exact PullbackComparison.topTransport_data s s' D rfl
    (boundaryEquiv_nontrivialPart (S.boundary.map fun A => A.comap q)) hN hN'

private theorem comap_eq_comap_comap {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem transport_comap_topMap [AlgebraicGeometry.Flat q] (_hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid) (M : S.scheme.IdealSheafData) :
    (s.transport s.length M).comap D.topMap = s'.transport s'.length (M.comap q) := by
  have hz0s : s.toMarkedSeq.toBlowupSeq.structMap 0 = s.isoZero.hom := by
    rw [structMap_toMarkedSeq_eq_proj s 0, MarkedBlowupData.proj_eq_toBlowupData_proj,
      BlowupData.proj_zero]
  have hz0s' : s'.toMarkedSeq.toBlowupSeq.structMap 0 = s'.isoZero.hom := by
    rw [structMap_toMarkedSeq_eq_proj s' 0, MarkedBlowupData.proj_eq_toBlowupData_proj,
      BlowupData.proj_zero]
  have hsq := PullbackComparison.mapTo_structMap D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [hz0s, hz0s'] at hsq
  have hs : s.transport 0 M = M.comap s.isoZero.hom := BlowupData.transport_zero _ M
  have hs' : s'.transport 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    BlowupData.transport_zero _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (comap_eq_comap_comap s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    comap_eq_comap_comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.transport 0 M).comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have hzero : s'.transport 0 (M.comap q)
      = (s.transport 0 M).comap (D.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (PullbackComparison.topTransport_family D (fun i => s.transport i M)
    (fun j => s'.transport j (M.comap q)) ?_ ?_ hzero ?_ ?_).symm
  · intro i hi
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s.toMarkedSeq i hi
  · intro j hj
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV' s'.toMarkedSeq j hj
  · intro i _
    exact BlowupData.transport_succ _ i M
  · intro j _
    exact BlowupData.transport_succ _ j (M.comap q)

theorem topBoundary_comap_eq_top [AlgebraicGeometry.Flat q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid)
    (i : ℕ) (hi : i < S.boundary.length) (hdead : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (le_length_topBoundary S s))).comap D.topMap =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (le_length_topBoundary S s))
      = s.transport s.length (S.boundary[i]'hi) := topBoundary_getElem S s i hi
  have h2 := transport_comap_topMap S q s s' D hstar hV hV' (S.boundary[i]'hi)
  rw [h1, h2, hdead, BlowupData.transport_top]
  rfl

theorem topBoundary_comap_getElem [AlgebraicGeometry.Flat q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid)
    (i : ℕ) (hi : i < S.boundary.length) (hlive : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (le_length_topBoundary S s))).comap D.topMap =
      (s'.boundary s'.length)[survCount S q i]'(lt_of_lt_of_le
        (survCount_lt S q i hi hlive) (le_length_topBoundary (trimTriple S q) s')) := by
  have h1 := topBoundary_getElem S s i hi
  have h2 := topBoundary_getElem (trimTriple S q) s' (survCount S q i)
    (survCount_lt S q i hi hlive)
  have h3 := trim_boundary_getElem S q i hi hlive
  rw [h1, h2, h3]
  exact transport_comap_topMap S q s s' D hstar hV hV' (S.boundary[i]'hi)

private theorem boundaryEquiv_take_succ_of_eq_top {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : MarkedTriple.BoundaryEquiv ((L.take n).map f) M) :
    MarkedTriple.BoundaryEquiv ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact boundaryEquiv_append_top h

private theorem boundaryEquiv_take_succ_of_getElem_eq {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : MarkedTriple.BoundaryEquiv ((L.take n).map f) (M.take m)) :
    MarkedTriple.BoundaryEquiv ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact boundaryEquiv_append h (boundaryEquiv_refl _)

theorem topBoundary_take_equiv [AlgebraicGeometry.Flat q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      MarkedTriple.BoundaryEquiv
        (((s.boundary s.length).take n).map fun A => A.comap D.topMap)
        ((s'.boundary s'.length).take (survCount S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [survCount_zero]
      simp only [List.take_zero, List.map_nil]
      exact boundaryEquiv_refl _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (le_length_topBoundary S s)
      by_cases hdead : (S.boundary[n]'hi).comap q = ⊤
      · have hsc : survCount S q (n + 1) = survCount S q n :=
          survCount_succ_of_eq_top S q n hi hdead
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.topMap = ⊤ :=
          topBoundary_comap_eq_top S q s s' D hstar hV hV' n hi hdead
        rw [hsc]
        exact boundaryEquiv_take_succ_of_eq_top (fun A => A.comap D.topMap)
          (s.boundary s.length) n hnlt htop _ ihn
      · have hsc : survCount S q (n + 1) = survCount S q n + 1 :=
          survCount_succ_of_ne_top S q n hi hdead
        have hclt : survCount S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (survCount_lt S q n hi hdead)
            (le_length_topBoundary (trimTriple S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.topMap
            = (s'.boundary s'.length)[survCount S q n]'hclt :=
          topBoundary_comap_getElem S q s s' D hstar hV hV' n hi hdead
        rw [hsc]
        exact boundaryEquiv_take_succ_of_getElem_eq (fun A => A.comap D.topMap)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (survCount S q n) hclt hgp ihn

private theorem boundaryEquiv_congr {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L M) (hL : L' = L) (hM : M' = M) :
    MarkedTriple.BoundaryEquiv L' M' := by
  subst hL
  subst hM
  exact h

theorem topBoundary_drop_equiv [AlgebraicGeometry.Flat q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid) :
    MarkedTriple.BoundaryEquiv
      ((s'.boundary s'.length).drop (trimTriple S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.topMap) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s.toMarkedSeq i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV' s'.toMarkedSeq j hj
  have hfull : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.topMap) :=
    (PullbackComparison.topTransport_data s s' D rfl
      (boundaryEquiv_nontrivialPart (S.boundary.map fun A => A.comap q)) hN hN').2
  have htake := topBoundary_take_equiv S q s s' D hstar hV hV' S.boundary.length le_rfl
  rw [survCount_length] at htake
  have hsplit' : (s'.boundary s'.length).take (trimTriple S q).boundary.length ++
      (s'.boundary s'.length).drop (trimTriple S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.topMap) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.topMap) =
      (s.boundary s.length).map fun A => A.comap D.topMap := by
    rw [← List.map_append, List.take_append_drop]
  refine boundaryEquiv_cancel_left ?_ htake.symm
  exact boundaryEquiv_congr hfull hsplit' hsplit

private theorem tuned_comap_of_smooth (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (hsp : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hsh : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    Hironaka.tuned k (h ≫ p) (I.comap h) m = (Hironaka.tuned k p I m).comap h := by
  have := hsp
  have := hfp
  have := hsh
  have := hfc
  exact Hironaka.tuned_comap k p h I m

private theorem tuned_congr (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    Hironaka.tuned k p I m = Hironaka.tuned k p' I' m := by
  subst hI
  subst hp
  rfl

theorem tunedTop_comap_topMap [AlgebraicGeometry.Smooth q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (trimTriple S q).structMap))
    (hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap)) :
    (CallStep.tunedTop S s hftS).comap D.topMap = CallStep.tunedTop (trimTriple S q) s' hftT := by
  have hsmtop : AlgebraicGeometry.Smooth D.topMap := PullbackComparison.smooth_topMap D
  have hcomp : D.topMap ≫ (s.proj s.length ≫ S.structMap)
      = s'.proj s'.length ≫ (q ≫ S.structMap) := topMap_comp_structMap S q s s' D
  have hftT2 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.structMap)) := hftT
  have hftcomp : AlgebraicGeometry.LocallyOfFiniteType
      (D.topMap ≫ (s.proj s.length ≫ S.structMap)) := by
    rw [hcomp]
    exact hftT2
  have hid : s'.ideal s'.length = (s.ideal s.length).comap D.topMap :=
    (topMap_ideal_boundary S q s s' D hstar hV hV').1
  have e1 := CallStep.tunedTop_eq S s hftS
  have e2 := CallStep.tunedTop_eq (trimTriple S q) s' hftT
  have h1 : (CallStep.tunedTop S s hftS).comap D.topMap
      = (Hironaka.tuned S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length)
          S.mult).comap D.topMap :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.topMap) e1
  have h2 := tuned_comap_of_smooth S.base (s.proj s.length ≫ S.structMap) D.topMap
    hsm hftS hsmtop hftcomp (s.ideal s.length) S.mult
  have h3 := tuned_congr S.base (D.topMap ≫ (s.proj s.length ≫ S.structMap))
    (s'.proj s'.length ≫ (q ≫ S.structMap)) hftcomp hftT2 hcomp
    ((s.ideal s.length).comap D.topMap) (s'.ideal s'.length) hid.symm S.mult
  have h4 : Hironaka.tuned S.base (s'.proj s'.length ≫ (q ≫ S.structMap))
      (s'.ideal s'.length) S.mult = CallStep.tunedTop (trimTriple S q) s' hftT := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem markedTriple_mk_congr {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    MarkedTriple.mk k X p I m E = MarkedTriple.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem pullback_callTriple [AlgebraicGeometry.Smooth q] (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (trimTriple S q).Valid)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (trimTriple S q).structMap))
    (hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep keep' : ℕ) :
    ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (s'.obj s'.length)
          (D.topMap ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
          D.topMap).withBoundary
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.topMap)
          ((s'.boundary s'.length).drop keep')) =
      MaxContactStep.callTriple (trimTriple S q) s' hftT
        (extra.map fun A => A.comap D.topMap) keep' := by
  refine markedTriple_mk_congr (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.topMap ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
    (p' := (MaxContactStep.callTriple (trimTriple S q) s' hftT
      (extra.map fun A => A.comap D.topMap) keep').structMap)
    (I := (MaxContactStep.callTriple S s hftS extra keep).ideal.comap D.topMap)
    (I' := (MaxContactStep.callTriple (trimTriple S q) s' hftT
      (extra.map fun A => A.comap D.topMap) keep').ideal)
    (m := (MaxContactStep.callTriple S s hftS extra keep).mult)
    (m' := (MaxContactStep.callTriple (trimTriple S q) s' hftT
      (extra.map fun A => A.comap D.topMap) keep').mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.topMap) ((s'.boundary s'.length).drop keep'))
    (E' := (MaxContactStep.callTriple (trimTriple S q) s' hftT
      (extra.map fun A => A.comap D.topMap) keep').boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [CallStep.structMap_callTriple]
    exact topMap_comp_structMap S q s s' D
  · simp only [CallStep.ideal_callTriple]
    exact tunedTop_comap_topMap S q s s' D hstar hV hV' hftS hftT hsm
  · rfl
  · rfl

end Comparison

end StepTwoTrim

end Hironaka

end
