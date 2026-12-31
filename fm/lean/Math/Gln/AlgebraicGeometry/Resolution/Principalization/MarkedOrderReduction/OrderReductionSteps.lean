import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem comap_eqToHom_self {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem comap_eqToHom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem map_comap_eqToHom_self {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eqToHom_self]

private theorem map_comap_eqToHom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, comap_eqToHom_trans]

private theorem proj_cancel_aux {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem blowupData_center_congr {X : Scheme.{u}} {d d' : BlowupData X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (comap_eqToHom_self hobj _).symm

private theorem blowupData_map_congr {X : Scheme.{u}} {d d' : BlowupData X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem map_sandwich_aux {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (hi0 : B = B'') (hi1 : A = A'')
    (key0 : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom hi0 = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at key0 L ⊢
  exact L.symm.trans key0.symm

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure IsPrefix (s t : MarkedBlowupData p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  boundary_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem IsPrefix.refl (s : MarkedBlowupData p I m E) : s.IsPrefix s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (comap_eqToHom_self _ _).symm
  · intro i hi
    exact (map_comap_eqToHom_self _ _).symm
  · intro i hi
    exact (comap_eqToHom_self _ _).symm
  · intro i hi
    simp

theorem IsPrefix.trans {s t r : MarkedBlowupData p I m E} (h : s.IsPrefix t)
    (h' : t.IsPrefix r) : s.IsPrefix r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), comap_eqToHom_trans]
  · intro i hi
    rw [h.boundary_eq i hi, h'.boundary_eq i (hi.trans hlen), map_comap_eqToHom_trans]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), comap_eqToHom_trans]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem isPrefix_concat (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u}) : s.IsPrefix (s.concat t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.concat t hinv).obj i := fun i hi =>
    (s.concat_obj_le t hinv hi).symm
  have hbd : (s.concat t hinv).toBlowupData = s.concatData t := s.concat_toBlowupData t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MarkedBlowupData.concat_length]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.concat t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.concat_proj t hinv i]
      exact s.concatProj_le t hi
    exact proj_cancel_aux (s.proj i) ((s.concat t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.concat t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.concat_ideal t hinv i]
      exact s.concatIdeal_le t hi
    rw [key, comap_eqToHom_trans, comap_eqToHom_self]
  · intro i hi
    have key : (s.concat t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.concat_boundary t hinv i]
      exact s.concatBoundary_le t hi
    rw [key, map_comap_eqToHom_trans, map_comap_eqToHom_self]
  · intro i hi
    rw [blowupData_center_congr hbd i (congrArg (fun d => BlowupData.obj d i) hbd),
      s.concatData_center_lt t hi, comap_eqToHom_trans, comap_eqToHom_trans, comap_eqToHom_self]
  · intro i hi
    have c0 : (s.concat t hinv).obj i = (s.concatData t).obj i :=
      congrArg (fun d => BlowupData.obj d i) hbd
    have c1 : (s.concat t hinv).obj (i + 1) = (s.concatData t).obj (i + 1) :=
      congrArg (fun d => BlowupData.obj d (i + 1)) hbd
    exact map_sandwich_aux (s.map i) ((s.concat t hinv).map i) ((s.concatData t).map i)
      c0 c1 _ _ _ _ (blowupData_map_congr hbd i c0 c1) (s.concatData_map_lt t hi)

end MarkedBlowupData

section Invariants

def topNonMonomial (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  nonMonomialPart (s.boundary s.length) (s.ideal s.length)

def phaseOneInv (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : ℕ :=
  maxOrderNat (topNonMonomial T s)

def PhaseOneCont (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ phaseOneInv T s ∧
    (coSupport (topNonMonomial T s) (phaseOneInv T s)).Nonempty

theorem phaseOneCont_iff (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    PhaseOneCont T s ↔
      T.mult ≤ phaseOneInv T s ∧
        (coSupport (topNonMonomial T s) (phaseOneInv T s)).Nonempty :=
  Iff.rfl

def phaseTwoInv (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : ℕ :=
  maxOrderOnNat (topNonMonomial T s) (coSupport (s.ideal s.length) T.mult)

def PhaseTwoCont (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : Prop :=
  1 ≤ phaseTwoInv T s

theorem phaseTwoCont_iff (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    PhaseTwoCont T s ↔ 1 ≤ phaseTwoInv T s :=
  Iff.rfl

def phaseTwoIdeal (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  topNonMonomial T s ^ T.mult ⊔ s.ideal s.length ^ phaseTwoInv T s

theorem topTriple_dim (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (topTriple T s J μ).dim = schemeDim (s.obj s.length) :=
  rfl

end Invariants

section Call

def callSeq (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (topTriple T s J μ).dim ≤ T.dim) :
    MarkedBlowupSeq (s.proj s.length ≫ T.structMap) J μ (s.boundary s.length) :=
  rc (topTriple T s J μ) hd

theorem callStep_eq_appendCall (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (topTriple T s J μ).dim ≤ T.dim) :
    callStep hinv T rc s J μ = appendCall hinv s J μ (callSeq T rc s J μ hd) := by
  unfold callStep callSeq
  rw [dif_pos hd]

theorem callStep_eq_self_of_not_dim (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (topTriple T s J μ).dim ≤ T.dim) :
    callStep hinv T rc s J μ = s := by
  unfold callStep
  rw [dif_neg hd]

theorem callStep_eq_concat (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (topTriple T s J μ).dim ≤ T.dim)
    (hm : (MarkedBlowupData.ofMarkedSeq (callSeq T rc s J μ hd)).toBlowupData.IsMarked
      (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length)) :
    callStep hinv T rc s J μ =
      s.concat
        ((MarkedBlowupData.ofMarkedSeq (callSeq T rc s J μ hd)).toBlowupData.toMarkedData
          (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : remarkSeq s J μ (callSeq T rc s J μ hd) =
      some ((MarkedBlowupData.ofMarkedSeq (callSeq T rc s J μ hd)).toBlowupData.toMarkedData
        (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold remarkSeq
    exact dif_pos hm
  rw [callStep_eq_appendCall hinv T rc s J μ hd]
  unfold appendCall
  rw [hr]

end Call

section Loops

variable (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
  (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)

def phaseOneStep (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  callStep hinv T rc s (topNonMonomial T s) (phaseOneInv T s)

def phaseTwoStep (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  callStep hinv T rc s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)

theorem phaseOneLoop_zero :
    phaseOneLoop hinv T rc 0 = emptyMarkedData T.structMap T.ideal T.mult T.boundary :=
  rfl

theorem phaseOneLoop_succ_of_cont (f : ℕ) (h : PhaseOneCont T (phaseOneLoop hinv T rc f)) :
    phaseOneLoop hinv T rc (f + 1) = phaseOneStep hinv T rc (phaseOneLoop hinv T rc f) := by
  rw [phaseOneLoop]
  exact if_pos h

theorem phaseOneLoop_succ_of_not_cont (f : ℕ) (h : ¬ PhaseOneCont T (phaseOneLoop hinv T rc f)) :
    phaseOneLoop hinv T rc (f + 1) = phaseOneLoop hinv T rc f := by
  rw [phaseOneLoop]
  exact if_neg h

theorem phaseOneLoop_eq_of_not_cont (f : ℕ) (h : ¬ PhaseOneCont T (phaseOneLoop hinv T rc f)) :
    ∀ g, f ≤ g → phaseOneLoop hinv T rc g = phaseOneLoop hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ PhaseOneCont T (phaseOneLoop hinv T rc n) := by
      rw [ih]
      exact h
    rw [phaseOneLoop_succ_of_not_cont hinv T rc n hn']
    exact ih

theorem phaseOneLoop_eq_of_exists_stop (F : ℕ)
    (h : ∃ f ≤ F, ¬ PhaseOneCont T (phaseOneLoop hinv T rc f)) :
    ∀ g, F ≤ g → phaseOneLoop hinv T rc g = phaseOneLoop hinv T rc F := by
  obtain ⟨f, hfF, hf⟩ := h
  intro g hg
  have key := phaseOneLoop_eq_of_not_cont hinv T rc f hf
  rw [key g (hfF.trans hg), key F hfF]

theorem phaseOne_eq :
    phaseOne hinv T rc =
      phaseOneLoop hinv T rc (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) :=
  rfl

theorem phaseTwoLoop_zero (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    phaseTwoLoop hinv T rc s₀ 0 = s₀ :=
  rfl

theorem phaseTwoLoop_succ_of_cont (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (f : ℕ) (h : PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ f)) :
    phaseTwoLoop hinv T rc s₀ (f + 1) =
      phaseTwoStep hinv T rc (phaseTwoLoop hinv T rc s₀ f) := by
  rw [phaseTwoLoop]
  exact if_pos h

theorem phaseTwoLoop_succ_of_not_cont
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ f)) :
    phaseTwoLoop hinv T rc s₀ (f + 1) = phaseTwoLoop hinv T rc s₀ f := by
  rw [phaseTwoLoop]
  exact if_neg h

theorem phaseTwoLoop_eq_of_not_cont
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ f)) :
    ∀ g, f ≤ g → phaseTwoLoop hinv T rc s₀ g = phaseTwoLoop hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [phaseTwoLoop_succ_of_not_cont hinv T rc s₀ n hn']
    exact ih

theorem phaseTwoLoop_eq_of_exists_stop
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ f)) :
    ∀ g, F ≤ g → phaseTwoLoop hinv T rc s₀ g = phaseTwoLoop hinv T rc s₀ F := by
  obtain ⟨f, hfF, hf⟩ := h
  intro g hg
  have key := phaseTwoLoop_eq_of_not_cont hinv T rc s₀ f hf
  rw [key g (hfF.trans hg), key F hfF]

theorem phaseTwo_eq :
    phaseTwo hinv T rc =
      phaseTwoLoop hinv T rc (phaseOne hinv T rc)
        (phaseTwoInv T (phaseOne hinv T rc) + 1) :=
  rfl

theorem orderRedData_eq :
    orderRedData hinv T rc =
      (phaseTwo hinv T rc).concat
        (MarkedBlowupData.ofMarkedSeq
          (monomialPrincipalization hinv
            (topTriple T (phaseTwo hinv T rc)
              ((phaseTwo hinv T rc).ideal (phaseTwo hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem orderRedAlg_eq (h : (coSupport T.ideal T.mult).Nonempty) :
    orderRedAlg hinv T rc = (orderRedData hinv T rc).toMarkedSeq := by
  unfold orderRedAlg
  rw [if_neg h.ne_empty]

end Loops

end Hironaka

end
