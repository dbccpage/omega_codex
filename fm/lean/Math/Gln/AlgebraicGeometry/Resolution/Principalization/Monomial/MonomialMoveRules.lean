import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def monomialOneStep (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  oneStep (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (topCenter s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_length (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).length = 1 :=
  oneStep_length h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_obj_zero (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).obj 0 = s.obj s.length :=
  oneStep_obj_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_obj_succ (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) (i : ℕ) :
    (monomialOneStep s h).obj (i + 1) = blowup (topCenter s) :=
  oneStep_obj_succ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem monomialOneStep_center_zero (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).center 0 = topCenter s :=
  oneStep_center_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_map_zero (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).map 0 = blowup.proj (topCenter s) :=
  oneStep_map_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_proj_one (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).proj 1 = blowup.proj (topCenter s) :=
  oneStep_proj_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_ideal_one (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).ideal 1 =
      twist ((s.ideal s.length).comap (blowup.proj (topCenter s)))
        ((topCenter s).comap (blowup.proj (topCenter s))) m :=
  oneStep_ideal_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem monomialOneStep_boundary_one (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).boundary 1 =
      List.map (strictTransform (blowup.proj (topCenter s)) (topCenter s))
          (s.boundary s.length) ++
        [exceptionalIdeal (blowup.proj (topCenter s)) (topCenter s)] :=
  oneStep_boundary_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem monomialOneStep_isoZero_hom (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).isoZero.hom = eqToHom (monomialOneStep_obj_zero s h) := by
  rfl

theorem monomialOneStep_isoZero_inv (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) :
    (monomialOneStep s h).isoZero.inv = eqToHom (monomialOneStep_obj_zero s h).symm :=
  rfl

theorem monomialStep_eq_concat (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    monomialStep hinv s = s.concat (monomialOneStep s h) hinv := by
  unfold monomialStep monomialOneStep
  rw [dif_pos h]

theorem monomialStep_length (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    (monomialStep hinv s).length = s.length + 1 := by
  rw [monomialStep_eq_concat hinv s h, concat_length, monomialOneStep_length]

theorem monomial_lemma12 (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) (n : ℕ) :
    Stalls hinv s n ↔ ¬ MonomialDef1 (monomialIterate hinv s n) := by
  constructor
  · intro h hstep
    have hl := monomialStep_length hinv (monomialIterate hinv s n) hstep
    have h' : (monomialStep hinv (monomialIterate hinv s n)).length
        = (monomialIterate hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (monomialStep hinv (monomialIterate hinv s n)).length
        = (monomialIterate hinv s n).length
    unfold monomialStep
    rw [dif_neg h]

theorem monomialStep_obj_succ (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    (monomialStep hinv s).obj (s.length + 1) = blowup (topCenter s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [monomialStep_eq_concat hinv s h, concat_obj_gt s (monomialOneStep s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, monomialOneStep_obj_succ s h 0]

theorem monomialStep_ideal_succ (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    (monomialStep hinv s).ideal (s.length + 1) =
      (twist ((s.ideal s.length).comap (blowup.proj (topCenter s)))
          ((topCenter s).comap (blowup.proj (topCenter s))) m).comap
        (eqToHom (monomialStep_obj_succ hinv s h)) := by
  have key : ∀ d : MarkedBlowupData p I m E, d = s.concat (monomialOneStep s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = blowup (topCenter s),
        d.ideal (s.length + 1) =
          (twist ((s.ideal s.length).comap (blowup.proj (topCenter s)))
              ((topCenter s).comap (blowup.proj (topCenter s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [concat_ideal, concatIdeal_succ_junction, monomialOneStep_ideal_one]
    rfl
  exact key (monomialStep hinv s) (monomialStep_eq_concat hinv s h)
    (monomialStep_obj_succ hinv s h)

private theorem boundary_succ_of_eq_concat (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (h : MonomialDef1 s) (d : MarkedBlowupData p I m E)
    (hd : d = s.concat (monomialOneStep s h) hinv)
    (e : d.obj (s.length + 1) = blowup (topCenter s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (strictTransform (blowup.proj (topCenter s)) (topCenter s))
            (s.boundary s.length) ++
          [exceptionalIdeal (blowup.proj (topCenter s)) (topCenter s)]) := by
  subst hd
  refine Eq.trans (concat_boundary s (monomialOneStep s h) hinv (s.length + 1)) ?_
  refine Eq.trans (concatBoundary_succ_junction s (monomialOneStep s h)) ?_
  exact congrArg
    (List.map (fun D : (blowup (topCenter s)).IdealSheafData => D.comap (eqToHom e)))
    (monomialOneStep_boundary_one s h)

theorem monomialStep_boundary_succ (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    (monomialStep hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (monomialStep_obj_succ hinv s h)))
        (List.map (strictTransform (blowup.proj (topCenter s)) (topCenter s))
            (s.boundary s.length) ++
          [exceptionalIdeal (blowup.proj (topCenter s)) (topCenter s)]) :=
  boundary_succ_of_eq_concat hinv s h (monomialStep hinv s)
    (monomialStep_eq_concat hinv s h) (monomialStep_obj_succ hinv s h)

private theorem concatProj_of_sub_eq (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.concatData t).obj i = t.obj j) :
    s.concatProj t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact concatProj_gt s t hi

theorem monomialStep_proj_succ (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) :
    (monomialStep hinv s).proj (s.length + 1) =
      eqToHom (monomialStep_obj_succ hinv s h) ≫ blowup.proj (topCenter s) ≫ s.proj s.length := by
  have key : ∀ d : MarkedBlowupData p I m E, d = s.concat (monomialOneStep s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = blowup (topCenter s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ blowup.proj (topCenter s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [concat_proj,
      concatProj_of_sub_eq s (monomialOneStep s h) (s.length + 1) 1 (by omega) (by omega)
        (concatData_obj_succ_junction s (monomialOneStep s h)),
      monomialOneStep_proj_one]
    rfl
  exact key (monomialStep hinv s) (monomialStep_eq_concat hinv s h)
    (monomialStep_obj_succ hinv s h)

end MarkedBlowupData

section StopIndex

variable {k : Type u} [Field k] {X : Scheme.{u}}

def monomialStopIndex (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n}

theorem stalls_monomialStopIndex (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n) :
    MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) (monomialStopIndex hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem stepOK_of_lt_monomialStopIndex (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < monomialStopIndex hinv p I m E) :
    MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) := by
  have hn' : n < sInf {j : ℕ | MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) j} := hn
  have hstall : ¬ MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra hstep
  exact hstall
    ((MarkedBlowupData.monomial_lemma12 hinv (emptyMarkedData p I m E) n).mpr hstep)

theorem monomialStopIndex_eq_of_stalls (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (hstall : MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n)
    (hstep : ∀ j < n, MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) j)) :
    monomialStopIndex hinv p I m E = n := by
  have hne : ∃ j : ℕ, MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) j := ⟨n, hstall⟩
  have h1 : monomialStopIndex hinv p I m E ≤ n := Nat.sInf_le hstall
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E)
      (monomialStopIndex hinv p I m E) := Nat.sInf_mem hne
  exact ((MarkedBlowupData.monomial_lemma12 hinv _ _).mp hmem) (hstep _ hlt)

theorem monomialSeq_eq_iterate (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    monomialSeq hinv p I m E =
      MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E)
        (monomialStopIndex hinv p I m E) :=
  rfl

private theorem monomialIterate_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (n : ℕ) :
    (∀ j < n, MarkedBlowupData.MonomialDef1 (MarkedBlowupData.monomialIterate hinv s j)) →
      (MarkedBlowupData.monomialIterate hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [MarkedBlowupData.monomialIterate_zero, Nat.add_zero]
  | succ n ih =>
      intro hstep
      have h2 : MarkedBlowupData.MonomialDef1 (MarkedBlowupData.monomialIterate hinv s n) :=
        hstep n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      have e1 : (MarkedBlowupData.monomialIterate hinv s (n + 1)).length
          = (MarkedBlowupData.monomialIterate hinv s n).length + 1 := by
        rw [MarkedBlowupData.monomialIterate_succ,
          MarkedBlowupData.monomialStep_length hinv _ h2]
      omega

theorem monomialSeq_length (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (monomialSeq hinv p I m E).length = monomialStopIndex hinv p I m E := by
  have h := monomialIterate_length hinv (emptyMarkedData p I m E)
    (monomialStopIndex hinv p I m E)
    (fun j hj => stepOK_of_lt_monomialStopIndex hinv p I m E j hj)
  rw [monomialSeq_eq_iterate, h, emptyMarkedData_length, Nat.zero_add]

private theorem monomialStep_obj_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (MarkedBlowupData.monomialStep hinv d).obj i = d.obj i := by
  by_cases h : MarkedBlowupData.MonomialDef1 d
  · rw [MarkedBlowupData.monomialStep_eq_concat hinv d h]
    exact MarkedBlowupData.concat_obj_le d (MarkedBlowupData.monomialOneStep d h) hinv hi
  · have hs : MarkedBlowupData.monomialStep hinv d = d := by
      unfold MarkedBlowupData.monomialStep
      rw [dif_neg h]
    rw [hs]

private theorem length_le_monomialStep_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) :
    d.length ≤ (MarkedBlowupData.monomialStep hinv d).length := by
  by_cases h : MarkedBlowupData.MonomialDef1 d
  · rw [MarkedBlowupData.monomialStep_length hinv d h]
    omega
  · have hs : MarkedBlowupData.monomialStep hinv d = d := by
      unfold MarkedBlowupData.monomialStep
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem monomialIterate_length_le_and_obj_eq {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (j : ℕ) :
    d.length ≤ (MarkedBlowupData.monomialIterate hinv d j).length ∧
      ∀ i ≤ d.length, (MarkedBlowupData.monomialIterate hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [MarkedBlowupData.monomialIterate_zero])
      · intro i _
        rw [MarkedBlowupData.monomialIterate_zero]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [MarkedBlowupData.monomialIterate_succ]
        exact length_le_monomialStep_length hinv (MarkedBlowupData.monomialIterate hinv d j)
      · intro i hi
        rw [MarkedBlowupData.monomialIterate_succ,
          monomialStep_obj_of_le hinv (MarkedBlowupData.monomialIterate hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem monomialIterate_add {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (a b : ℕ) :
    MarkedBlowupData.monomialIterate hinv d (a + b) =
      MarkedBlowupData.monomialIterate hinv (MarkedBlowupData.monomialIterate hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, MarkedBlowupData.monomialIterate_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, MarkedBlowupData.monomialIterate_succ,
        MarkedBlowupData.monomialIterate_succ, ih]

theorem monomialSeq_obj (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ monomialStopIndex hinv p I m E) :
    (monomialSeq hinv p I m E).obj n =
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).obj
        (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length := by
  have hlen : (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length = n := by
    have h := monomialIterate_length hinv (emptyMarkedData p I m E) n
      (fun j hj => stepOK_of_lt_monomialStopIndex hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [emptyMarkedData_length, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : monomialStopIndex hinv p I m E = n + (monomialStopIndex hinv p I m E - n) := by
    omega
  rw [monomialSeq_eq_iterate, hsplit, monomialIterate_add hinv (emptyMarkedData p I m E) n
    (monomialStopIndex hinv p I m E - n)]
  exact (monomialIterate_length_le_and_obj_eq hinv
    (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)
    (monomialStopIndex hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem comap_eqToHom_comap_eqToHom_symm {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem isPrefix_monomialIterate_succ {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) (j : ℕ) :
    (MarkedBlowupData.monomialIterate hinv s j).IsPrefix
      (MarkedBlowupData.monomialIterate hinv s (j + 1)) := by
  by_cases h : MarkedBlowupData.MonomialDef1 (MarkedBlowupData.monomialIterate hinv s j)
  · rw [MarkedBlowupData.monomialIterate_succ,
      MarkedBlowupData.monomialStep_eq_concat hinv _ h]
    exact MarkedBlowupData.isPrefix_concat _ _ hinv
  · have hs : MarkedBlowupData.monomialStep hinv (MarkedBlowupData.monomialIterate hinv s j)
        = MarkedBlowupData.monomialIterate hinv s j := by
      unfold MarkedBlowupData.monomialStep
      rw [dif_neg h]
    rw [MarkedBlowupData.monomialIterate_succ, hs]
    exact MarkedBlowupData.IsPrefix.refl _

private theorem isPrefix_monomialIterate_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) {i j : ℕ} (hij : i ≤ j) :
    (MarkedBlowupData.monomialIterate hinv s i).IsPrefix
      (MarkedBlowupData.monomialIterate hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact MarkedBlowupData.IsPrefix.refl _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact MarkedBlowupData.IsPrefix.refl _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (isPrefix_monomialIterate_succ hinv s n)

private theorem ideal_eq_comap_of_isPrefix {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : MarkedBlowupData p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.IsPrefix B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (comap_eqToHom_comap_eqToHom_symm (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem monomialSeq_ideal (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ monomialStopIndex hinv p I m E) :
    (monomialSeq hinv p I m E).ideal n =
      ((MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).ideal
          (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length).comap
        (eqToHom (monomialSeq_obj hinv p I m E n hn)) := by
  have hstep : ∀ j < n, MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) j) :=
    fun j hj => stepOK_of_lt_monomialStopIndex hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length = n := by
    rw [monomialIterate_length hinv (emptyMarkedData p I m E) n hstep,
      emptyMarkedData_length, Nat.zero_add]
  have hpre : (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).IsPrefix
      (monomialSeq hinv p I m E) := by
    rw [monomialSeq_eq_iterate]
    exact isPrefix_monomialIterate_of_le hinv (emptyMarkedData p I m E) hn
  exact ideal_eq_comap_of_isPrefix
    (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)
    (monomialSeq hinv p I m E) n hlen hpre (monomialSeq_obj hinv p I m E n hn)

private theorem comap_eqToHom_self {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem map_comap_eqToHom_self {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eqToHom_self]

private theorem comap_eqToHom_comp {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eqToHom_self]

private theorem map_comap_eqToHom_comp {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, comap_eqToHom_comp hAB hBC hAC]

private theorem monomialStep_boundary_of_le (hinv : IsoInvariance.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (h : MarkedBlowupData.MonomialDef1 s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (MarkedBlowupData.monomialStep hinv s).obj i = s.obj i) :
    (MarkedBlowupData.monomialStep hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : MarkedBlowupData p I m E,
      d = s.concat (MarkedBlowupData.monomialOneStep s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (MarkedBlowupData.concat_boundary s (MarkedBlowupData.monomialOneStep s h) hinv i) ?_
    exact MarkedBlowupData.concatBoundary_le s (MarkedBlowupData.monomialOneStep s h) hi
  exact key (MarkedBlowupData.monomialStep hinv s)
    (MarkedBlowupData.monomialStep_eq_concat hinv s h) ho

private theorem monomialIterate_boundary_of_le (hinv : IsoInvariance.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, MarkedBlowupData.MonomialDef1 (MarkedBlowupData.monomialIterate hinv s j)) →
      ∀ ho : (MarkedBlowupData.monomialIterate hinv s d).obj i = s.obj i,
        (MarkedBlowupData.monomialIterate hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (map_comap_eqToHom_self ho (s.boundary i)).symm
  | succ d ih =>
      intro hstep ho
      have h2 : MarkedBlowupData.MonomialDef1 (MarkedBlowupData.monomialIterate hinv s d) :=
        hstep d (Nat.lt_succ_self d)
      have hlen : (MarkedBlowupData.monomialIterate hinv s d).length = s.length + d :=
        monomialIterate_length hinv s d (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (MarkedBlowupData.monomialIterate hinv s d).length := by omega
      have hobj1 : (MarkedBlowupData.monomialStep hinv
            (MarkedBlowupData.monomialIterate hinv s d)).obj i
          = (MarkedBlowupData.monomialIterate hinv s d).obj i :=
        monomialStep_obj_of_le hinv (MarkedBlowupData.monomialIterate hinv s d) i hi'
      have hobj2 : (MarkedBlowupData.monomialIterate hinv s d).obj i = s.obj i :=
        Eq.trans hobj1.symm ho
      have hstep1 := monomialStep_boundary_of_le hinv
        (MarkedBlowupData.monomialIterate hinv s d) h2 i hi' hobj1
      have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hobj2
      exact Eq.trans hstep1
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom hobj1))) hprev)
          (map_comap_eqToHom_comp hobj1 hobj2 ho (s.boundary i)))

private theorem boundary_eq_map_comap_of_length_eq
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : MarkedBlowupData p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem monomialSeq_boundary (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ monomialStopIndex hinv p I m E) :
    (monomialSeq hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (monomialSeq_obj hinv p I m E n hn)))
        ((MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).boundary
          (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length) := by
  have hsteps0 : ∀ j < n, MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) j) :=
    fun j hj => stepOK_of_lt_monomialStopIndex hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length = n := by
    rw [monomialIterate_length hinv (emptyMarkedData p I m E) n hsteps0,
      emptyMarkedData_length, Nat.zero_add]
  have h1 : n + (monomialStopIndex hinv p I m E - n) = monomialStopIndex hinv p I m E := by omega
  have hseq : monomialSeq hinv p I m E =
      MarkedBlowupData.monomialIterate hinv
        (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)
        (monomialStopIndex hinv p I m E - n) := by
    have h2 : MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E)
        (n + (monomialStopIndex hinv p I m E - n))
        = MarkedBlowupData.monomialIterate hinv
            (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)
            (monomialStopIndex hinv p I m E - n) :=
      monomialIterate_add hinv (emptyMarkedData p I m E) n (monomialStopIndex hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (monomialSeq_eq_iterate hinv p I m E) h2
  have hstepsn : ∀ j < monomialStopIndex hinv p I m E - n, MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv
        (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) j) := by
    intro j hj
    have h3 : MarkedBlowupData.monomialIterate hinv
        (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) j
        = MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) (n + j) :=
      (monomialIterate_add hinv (emptyMarkedData p I m E) n j).symm
    rw [h3]
    exact stepOK_of_lt_monomialStopIndex hinv p I m E (n + j) (by omega)
  have key : ∀ d : MarkedBlowupData p I m E,
      d = MarkedBlowupData.monomialIterate hinv
            (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)
            (monomialStopIndex hinv p I m E - n) →
      ∀ ho : d.obj n = (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).boundary n) := by
    rintro d rfl ho
    exact monomialIterate_boundary_of_le hinv
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) n (by omega)
      (monomialStopIndex hinv p I m E - n) hstepsn ho
  exact boundary_eq_map_comap_of_length_eq (monomialSeq hinv p I m E)
    (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) n
    (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length hlen
    (key (monomialSeq hinv p I m E) hseq) (monomialSeq_obj hinv p I m E n hn)

private theorem concat_center_eq_concatData_center {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u}) (i : ℕ) :
    (s.concat t hinv).center i = (s.concatData t).center i :=
  rfl

private theorem monomialStep_center_of_lt {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (i : ℕ) (hi : i < d.length)
    (e : (MarkedBlowupData.monomialStep hinv d).obj i = d.obj i) :
    (MarkedBlowupData.monomialStep hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : MarkedBlowupData.MonomialDef1 d
  · have key : ∀ D : MarkedBlowupData p I m E,
        D = d.concat (MarkedBlowupData.monomialOneStep d h) hinv →
        ∀ eD : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom eD) := by
      rintro D rfl eD
      refine Eq.trans
        (concat_center_eq_concatData_center d (MarkedBlowupData.monomialOneStep d h) hinv i) ?_
      exact MarkedBlowupData.concatData_center_lt d (MarkedBlowupData.monomialOneStep d h) hi
    exact key (MarkedBlowupData.monomialStep hinv d)
      (MarkedBlowupData.monomialStep_eq_concat hinv d h) e
  · have hs : MarkedBlowupData.monomialStep hinv d = d := by
      unfold MarkedBlowupData.monomialStep
      rw [dif_neg h]
    have key : ∀ D : MarkedBlowupData p I m E, D = d →
        ∀ eD : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom eD) := by
      rintro D rfl eD
      exact (comap_eqToHom_self eD _).symm
    exact key (MarkedBlowupData.monomialStep hinv d) hs e

private theorem monomialIterate_center_of_lt {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (MarkedBlowupData.monomialIterate hinv d j).obj i = d.obj i,
      (MarkedBlowupData.monomialIterate hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eqToHom_self e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (MarkedBlowupData.monomialIterate hinv d j).obj i = d.obj i :=
        (monomialIterate_length_le_and_obj_eq hinv d j).2 i (le_of_lt hi)
      have hij : i < (MarkedBlowupData.monomialIterate hinv d j).length :=
        lt_of_lt_of_le hi (monomialIterate_length_le_and_obj_eq hinv d j).1
      have e1 : (MarkedBlowupData.monomialStep hinv
            (MarkedBlowupData.monomialIterate hinv d j)).obj i
          = (MarkedBlowupData.monomialIterate hinv d j).obj i :=
        monomialStep_obj_of_le hinv (MarkedBlowupData.monomialIterate hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (monomialStep_center_of_lt hinv (MarkedBlowupData.monomialIterate hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_eqToHom_comp e1 e2 e (d.center i)

private theorem monomialStep_center_junction {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (h : MarkedBlowupData.MonomialDef1 d) (i : ℕ) (hi : i = d.length)
    (e : (MarkedBlowupData.monomialStep hinv d).obj i = d.obj d.length) :
    (MarkedBlowupData.monomialStep hinv d).center i =
      (MarkedBlowupData.topCenter d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : MarkedBlowupData p I m E,
      D = d.concat (MarkedBlowupData.monomialOneStep d h) hinv →
      ∀ eD : D.obj d.length = d.obj d.length,
        D.center d.length = (MarkedBlowupData.topCenter d).comap (eqToHom eD) := by
    rintro D rfl eD
    have hc : (d.concatData (MarkedBlowupData.monomialOneStep d h)).obj d.length
        = d.obj d.length :=
      MarkedBlowupData.concatData_obj_le d (MarkedBlowupData.monomialOneStep d h) (le_refl d.length)
    have e3 : (d.concatData (MarkedBlowupData.monomialOneStep d h)).obj d.length
        = (MarkedBlowupData.monomialOneStep d h).obj 0 :=
      hc.trans (MarkedBlowupData.monomialOneStep_obj_zero d h).symm
    have s1 : (d.concat (MarkedBlowupData.monomialOneStep d h) hinv).center d.length
        = (((MarkedBlowupData.monomialOneStep d h).center 0).comap
            (MarkedBlowupData.monomialOneStep d h).isoZero.inv).comap (eqToHom hc) :=
      MarkedBlowupData.concatData_center_junction d (MarkedBlowupData.monomialOneStep d h)
    have s2 : (((MarkedBlowupData.monomialOneStep d h).center 0).comap
            (MarkedBlowupData.monomialOneStep d h).isoZero.inv).comap (eqToHom hc)
        = (((MarkedBlowupData.monomialOneStep d h).center 0).comap
            (eqToHom (MarkedBlowupData.monomialOneStep_obj_zero d h).symm)).comap (eqToHom hc) := by
      rw [MarkedBlowupData.monomialOneStep_isoZero_inv]
    have s3 : (((MarkedBlowupData.monomialOneStep d h).center 0).comap
            (eqToHom (MarkedBlowupData.monomialOneStep_obj_zero d h).symm)).comap (eqToHom hc)
        = ((MarkedBlowupData.monomialOneStep d h).center 0).comap (eqToHom e3) :=
      comap_eqToHom_comp hc (MarkedBlowupData.monomialOneStep_obj_zero d h).symm e3
        ((MarkedBlowupData.monomialOneStep d h).center 0)
    have s4 : ((MarkedBlowupData.monomialOneStep d h).center 0).comap (eqToHom e3)
        = (MarkedBlowupData.topCenter d).comap (eqToHom eD) := by
      rw [MarkedBlowupData.monomialOneStep_center_zero]
      rfl
    exact s1.trans (s2.trans (s3.trans s4))
  exact key (MarkedBlowupData.monomialStep hinv d)
    (MarkedBlowupData.monomialStep_eq_concat hinv d h) e

private theorem center_eq_topCenter_comap {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoInvariance.{u})
    (d : MarkedBlowupData p I m E) (n : ℕ) (hlen : d.length = n)
    (h : MarkedBlowupData.MonomialDef1 d) (r : ℕ) (D : MarkedBlowupData p I m E)
    (hD : D = MarkedBlowupData.monomialIterate hinv (MarkedBlowupData.monomialStep hinv d) r)
    (eD : D.obj n = d.obj d.length) :
    D.center n = (MarkedBlowupData.topCenter d).comap (eqToHom eD) := by
  subst hD
  have hl1 : (MarkedBlowupData.monomialStep hinv d).length = n + 1 := by
    rw [MarkedBlowupData.monomialStep_length hinv d h, hlen]
  have hn1 : n < (MarkedBlowupData.monomialStep hinv d).length := by omega
  have e1 : (MarkedBlowupData.monomialIterate hinv
        (MarkedBlowupData.monomialStep hinv d) r).obj n
      = (MarkedBlowupData.monomialStep hinv d).obj n :=
    (monomialIterate_length_le_and_obj_eq hinv (MarkedBlowupData.monomialStep hinv d) r).2 n
      (le_of_lt hn1)
  have ejunc : (MarkedBlowupData.monomialStep hinv d).obj n = d.obj d.length :=
    (monomialStep_obj_of_le hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [monomialIterate_center_of_lt hinv (MarkedBlowupData.monomialStep hinv d) n hn1 r e1,
    monomialStep_center_junction hinv d h n hlen.symm ejunc]
  exact comap_eqToHom_comp e1 ejunc eD (MarkedBlowupData.topCenter d)

theorem monomialSeq_center (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < monomialStopIndex hinv p I m E) :
    (monomialSeq hinv p I m E).center n =
      (MarkedBlowupData.topCenter
          (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n)).comap
        (eqToHom (monomialSeq_obj hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n).length = n := by
    have h := monomialIterate_length hinv (emptyMarkedData p I m E) n
      (fun j hj => stepOK_of_lt_monomialStopIndex hinv p I m E j (lt_trans hj hn))
    rw [emptyMarkedData_length, Nat.zero_add] at h
    exact h
  have hstep : MarkedBlowupData.MonomialDef1
      (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) :=
    stepOK_of_lt_monomialStopIndex hinv p I m E n hn
  have hsplit : monomialStopIndex hinv p I m E
      = (n + 1) + (monomialStopIndex hinv p I m E - (n + 1)) := by
    omega
  have h1 : MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E)
        (monomialStopIndex hinv p I m E)
      = MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E)
          ((n + 1) + (monomialStopIndex hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : monomialSeq hinv p I m E =
      MarkedBlowupData.monomialIterate hinv
        (MarkedBlowupData.monomialStep hinv
          (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n))
        (monomialStopIndex hinv p I m E - (n + 1)) := by
    rw [monomialSeq_eq_iterate, h1,
      monomialIterate_add hinv (emptyMarkedData p I m E) (n + 1)
        (monomialStopIndex hinv p I m E - (n + 1)),
      MarkedBlowupData.monomialIterate_succ]
  exact center_eq_topCenter_comap hinv
    (MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E) n) n
    hlen hstep (monomialStopIndex hinv p I m E - (n + 1)) (monomialSeq hinv p I m E) hseq
    (monomialSeq_obj hinv p I m E n (Nat.le_of_lt hn))

end StopIndex

namespace MarkedBlowupData

section Run

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def monomialStopAt (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) : ℕ :=
  sInf {n : ℕ | Stalls hinv s n}

theorem monomialStopAt_eq (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) :
    monomialStopAt hinv s = sInf {n : ℕ | Stalls hinv s n} :=
  rfl

def monomialRun (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) :
    MarkedBlowupData p I m E :=
  monomialIterate hinv s (monomialStopAt hinv s)

theorem monomialRun_eq (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) :
    monomialRun hinv s = monomialIterate hinv s (monomialStopAt hinv s) :=
  rfl

theorem not_stepOK_of_topCenter_eq_top (s : MarkedBlowupData p I m E)
    (h : topCenter s = ⊤) : ¬ MonomialDef1 s :=
  fun hs => hs.1 h

theorem monomialStopAt_eq_zero_of_not_stepOK (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (h : ¬ MonomialDef1 s) : monomialStopAt hinv s = 0 := by
  have h0 : Stalls hinv s 0 := (monomial_lemma12 hinv s 0).mpr h
  show sInf {n : ℕ | Stalls hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem monomialRun_eq_self_of_not_stepOK (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (h : ¬ MonomialDef1 s) : monomialRun hinv s = s := by
  have h0 : monomialStopAt hinv s = 0 := monomialStopAt_eq_zero_of_not_stepOK hinv s h
  show monomialIterate hinv s (monomialStopAt hinv s) = s
  rw [h0, monomialIterate_zero]

theorem monomialRun_eq_self_of_topCenter_eq_top (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (h : topCenter s = ⊤) : monomialRun hinv s = s :=
  monomialRun_eq_self_of_not_stepOK hinv s (not_stepOK_of_topCenter_eq_top s h)

private theorem monomialIterate_monomialStep_eq_succ (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (j : ℕ) :
    monomialIterate hinv (monomialStep hinv s) j = monomialIterate hinv s (j + 1) := by
  induction j with
  | zero =>
      show monomialStep hinv s = monomialIterate hinv s (0 + 1)
      rw [monomialIterate_succ, monomialIterate_zero]
  | succ j ih =>
      have h1 : monomialIterate hinv (monomialStep hinv s) (j + 1)
          = monomialStep hinv (monomialIterate hinv (monomialStep hinv s) j) :=
        monomialIterate_succ hinv (monomialStep hinv s) j
      have h2 : monomialIterate hinv s (j + 1 + 1)
          = monomialStep hinv (monomialIterate hinv s (j + 1)) :=
        monomialIterate_succ hinv s (j + 1)
      rw [h1, h2, ih]

private theorem stalls_monomialStep_iff_stalls_succ (hinv : IsoInvariance.{u})
    (s : MarkedBlowupData p I m E) (j : ℕ) :
    Stalls hinv (monomialStep hinv s) j ↔ Stalls hinv s (j + 1) := by
  have e1 : monomialIterate hinv (monomialStep hinv s) (j + 1)
      = monomialIterate hinv s (j + 1 + 1) :=
    monomialIterate_monomialStep_eq_succ hinv s (j + 1)
  have e2 : monomialIterate hinv (monomialStep hinv s) j
      = monomialIterate hinv s (j + 1) := monomialIterate_monomialStep_eq_succ hinv s j
  show (monomialIterate hinv (monomialStep hinv s) (j + 1)).length
      = (monomialIterate hinv (monomialStep hinv s) j).length ↔
    (monomialIterate hinv s (j + 1 + 1)).length = (monomialIterate hinv s (j + 1)).length
  rw [e1, e2]

theorem monomialRun_eq_run_step (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) (hex : ∃ n : ℕ, Stalls hinv s n) :
    monomialRun hinv s = monomialRun hinv (monomialStep hinv s) := by
  have hmem : Stalls hinv s (monomialStopAt hinv s) := Nat.sInf_mem hex
  have hne : monomialStopAt hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ MonomialDef1 (monomialIterate hinv s (monomialStopAt hinv s)) :=
      (monomial_lemma12 hinv s (monomialStopAt hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : monomialStopAt hinv s = (monomialStopAt hinv s - 1) + 1 := by omega
  have hmem' : Stalls hinv s ((monomialStopAt hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have hst1 : Stalls hinv (monomialStep hinv s) (monomialStopAt hinv s - 1) :=
    (stalls_monomialStep_iff_stalls_succ hinv s (monomialStopAt hinv s - 1)).mpr hmem'
  have hle1 : monomialStopAt hinv (monomialStep hinv s) ≤ monomialStopAt hinv s - 1 :=
    Nat.sInf_le hst1
  have hex2 : ∃ j : ℕ, Stalls hinv (monomialStep hinv s) j :=
    ⟨monomialStopAt hinv s - 1, hst1⟩
  have hmem2 : Stalls hinv (monomialStep hinv s) (monomialStopAt hinv (monomialStep hinv s)) :=
    Nat.sInf_mem hex2
  have hst2 : Stalls hinv s (monomialStopAt hinv (monomialStep hinv s) + 1) :=
    (stalls_monomialStep_iff_stalls_succ hinv s (monomialStopAt hinv (monomialStep hinv s))).mp
      hmem2
  have hle2 : monomialStopAt hinv s ≤ monomialStopAt hinv (monomialStep hinv s) + 1 :=
    Nat.sInf_le hst2
  have hEq : monomialStopAt hinv (monomialStep hinv s) = monomialStopAt hinv s - 1 := by omega
  show monomialIterate hinv s (monomialStopAt hinv s)
      = monomialIterate hinv (monomialStep hinv s) (monomialStopAt hinv (monomialStep hinv s))
  rw [hEq, monomialIterate_monomialStep_eq_succ hinv s (monomialStopAt hinv s - 1), ← hN]

theorem monomialRun_eq_run_concat (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : MonomialDef1 s) (hex : ∃ n : ℕ, Stalls hinv s n) :
    monomialRun hinv s = monomialRun hinv (s.concat (monomialOneStep s h) hinv) := by
  rw [← monomialStep_eq_concat hinv s h]
  exact monomialRun_eq_run_step hinv s h hex

theorem isPrefix_monomialRun (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E) :
    s.IsPrefix (monomialRun hinv s) := by
  rw [monomialRun_eq]
  have h := isPrefix_monomialIterate_of_le hinv s (Nat.zero_le (monomialStopAt hinv s))
  rwa [monomialIterate_zero] at h

end Run

end MarkedBlowupData

section RunSeq

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem monomialStopIndex_eq_monomialStopAt (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    monomialStopIndex hinv p I m E =
      MarkedBlowupData.monomialStopAt hinv (emptyMarkedData p I m E) :=
  rfl

theorem monomialSeq_eq_monomialRun (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    monomialSeq hinv p I m E =
      MarkedBlowupData.monomialRun hinv (emptyMarkedData p I m E) :=
  rfl

theorem monomialSeq_eq_monomialRun_concat (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : MarkedBlowupData.MonomialDef1 (emptyMarkedData p I m E))
    (hex : ∃ n : ℕ, MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n) :
    monomialSeq hinv p I m E =
      MarkedBlowupData.monomialRun hinv
        ((emptyMarkedData p I m E).concat
          (MarkedBlowupData.monomialOneStep (emptyMarkedData p I m E) h) hinv) := by
  rw [monomialSeq_eq_monomialRun]
  exact MarkedBlowupData.monomialRun_eq_run_concat hinv (emptyMarkedData p I m E) h hex

theorem monomialSeq_eq_self_of_not_stepOK (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ MarkedBlowupData.MonomialDef1 (emptyMarkedData p I m E)) :
    monomialSeq hinv p I m E = emptyMarkedData p I m E := by
  rw [monomialSeq_eq_monomialRun]
  exact MarkedBlowupData.monomialRun_eq_self_of_not_stepOK hinv (emptyMarkedData p I m E) h

theorem monomialSeq_eq_self_of_topCenter_eq_top (hinv : IsoInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : MarkedBlowupData.topCenter (emptyMarkedData p I m E) = ⊤) :
    monomialSeq hinv p I m E = emptyMarkedData p I m E :=
  monomialSeq_eq_self_of_not_stepOK hinv p I m E
    (MarkedBlowupData.not_stepOK_of_topCenter_eq_top (emptyMarkedData p I m E) h)

end RunSeq

end Hironaka

end
