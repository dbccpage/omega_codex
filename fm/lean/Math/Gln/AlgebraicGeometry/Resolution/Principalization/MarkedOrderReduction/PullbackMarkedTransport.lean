import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransformOffCenter
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace Hironaka

private theorem boundaryEquiv_append_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    MarkedTriple.BoundaryEquiv (L ++ [⊤]) L := by
  rw [MarkedTriple.boundaryEquiv_iff]
  induction L with
  | nil => simp [MarkedTriple.nontrivialPart]
  | cons D t ih =>
      simp only [MarkedTriple.nontrivialPart, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem boundaryEquiv_of_eq {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv A B) (e : C = B) : MarkedTriple.BoundaryEquiv A C := by
  subst e
  exact h

private theorem top_pow_mul {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem eqToHom_comap {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem eqToHom_comap_list {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem skip_step {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (hnoe : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      MarkedTriple.BoundaryEquiv ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := hnoe
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (strictTransform (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [strictTransform_comap_of_comap_center_eq_top (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.ideal_succ n hn
    simp only [exceptionalIdeal_eq] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.comap_mul_res, Scheme.IdealSheafData.comap_pow, he,
      top_pow_mul] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have hfun : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        strictTransform (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.boundary_succ n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      exceptionalIdeal_eq, he, hfun]
    exact boundaryEquiv_append_top _

namespace PullbackComparison

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def mapTo {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.map j hj ≫ s.down hi

theorem mapTo_def {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.mapTo j hj i hi = c.map j hj ≫ s.down hi := rfl

theorem mapTo_idx {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.mapTo j hj (c.idx j) le_rfl = c.map j hj := by
  rw [mapTo_def, BlowupSeq.down_refl_eq_id, Category.comp_id]

theorem mapTo_blowupMap {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.mapTo j hj i (le_of_lt hi) = c.mapTo j hj (i + 1) hi ≫ s.blowupMap i := by
  simp only [mapTo_def, BlowupSeq.blowupMap_eq_down, Category.assoc, BlowupSeq.down_trans]

theorem mapTo_structMap {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.mapTo j hj i hi ≫ s.structMap i = s'.structMap j ≫ φ := by
  rw [mapTo_def, Category.assoc, BlowupSeq.structMap_down]
  exact (c.isPullback j hj).w

private theorem idx_mono_of_le_length {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.idx_strictMono n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem idx_le_length {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.idx_lt j h)
  · have hje : j = s'.length := le_antisymm hj h
    subst hje
    exact le_of_eq c.idx_length

theorem comap_center_mapTo_eq_top {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (hmiss : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.mapTo j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.idx_le_length j hj)
  have hw : c.mapTo j hj i (le_of_lt hi) ≫ s.structMap i = s'.structMap j ≫ φ :=
    c.mapTo_structMap j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt hmiss _ hy ((s'.structMap j).base y) ?_
  have hb : (c.mapTo j hj i (le_of_lt hi) ≫ s.structMap i).base y
      = (s'.structMap j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem idx_unmatched_of_between {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' hEq
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := idx_mono_of_le_length c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := idx_mono_of_le_length c j' (le_of_lt hj') (j + 1) h
    omega

theorem idx_unmatched_of_lt_idx_zero {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' hEq
  have hm := idx_mono_of_le_length c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem flat_map {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem isPullback_step {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.mapTo (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj))
      (s'.blowupMap j) (s.blowupMap (c.idx j)) (c.map j (le_of_lt hj)) := by
  have hidxlt : c.idx j < s.length := c.idx_lt j hj
  have hbl : IsBlowup (s.blowupMap (c.idx j)) (s.center (c.idx j)) :=
    s.isBlowup_blowupMap _ hidxlt
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hbj : IsBlowup (s'.blowupMap j) (s'.center j) := s'.isBlowup_blowupMap j hj
  have hbl' : IsBlowup (s'.blowupMap j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.center_comap j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.exists_isPullback_of_flat (c.map j (le_of_lt hj)) hbl'
  have hcart0 : IsEffectiveCartier ((s'.center j).comap (s'.blowupMap j)) := by
    unfold Hironaka.IsBlowup at hbj
    exact hbj.1
  have hcart : IsEffectiveCartier
      ((s.center (c.idx j)).comap (s'.blowupMap j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.center_comap j hj]
    exact hcart0
  have hstep : c.mapTo (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj) ≫ s.blowupMap (c.idx j)
      = s'.blowupMap j ≫ c.map j (le_of_lt hj) := by
    rw [← c.mapTo_blowupMap (j + 1) hj (c.idx j) (c.idx_strictMono j hj), mapTo_def]
    exact (c.step j hj).symm
  have heq : c.mapTo (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj) = q :=
    hbl.hom_ext hcart hstep hq
  rw [heq]
  exact hsq

private def markedMapTo {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.mapTo j hj i hi

private def markedMap {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem markedMapTo_proj {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    markedMapTo s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.mapTo_structMap j hj i hi
  rw [MarkedBlowupData.toMarkedSeq_structMap, MarkedBlowupData.toMarkedSeq_structMap] at h
  exact h

private theorem markedMapTo_idx {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (j : ℕ) (hj : j ≤ s'.length) :
    markedMapTo s s' c j hj (c.idx j) le_rfl = markedMap s s' c j hj :=
  c.mapTo_idx j hj

theorem topTransport_data {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hI : I' = I.comap g)
    (hE : MarkedTriple.BoundaryEquiv E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.topMap)) := by
  subst hI
  have hrun : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (markedMapTo s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (markedMapTo s s' c j hj b hb) ∧
          MarkedTriple.BoundaryEquiv
            ((s.boundary a).map (fun D => D.comap (markedMapTo s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (markedMapTo s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, MarkedTriple.BoundaryEquiv.refl _⟩
    | succ nn ihb =>
        intro hb a hab hun
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨i1, b1⟩ := ihb hnb a han (fun t ht ht2 => hun t ht (Nat.lt_succ_of_lt ht2))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.idx_le_length j hj
          have hnlen : nn < s.length := lt_of_lt_of_le hnlt hlen
          have hntop : (s.center nn).comap (markedMapTo s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.comap_center_mapTo_eq_top j hj nn hnlt (hun nn han (Nat.lt_succ_self nn))
            rw [MarkedBlowupData.toMarkedSeq_center] at h0
            exact h0
          have hmt : markedMapTo s s' c j hj nn hnb
              = markedMapTo s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.mapTo_blowupMap j hj nn hnlt
            rw [MarkedBlowupData.toMarkedSeq_blowupMap] at h0
            exact h0
          have htop2 : (s.center nn).comap
              (markedMapTo s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact hntop
          obtain ⟨i2, b2⟩ := skip_step s nn hnlen (markedMapTo s s' c j hj (nn + 1) hb)
            (hN (nn + 1) hnlen) htop2
          constructor
          · refine i1.trans ?_
            rw [hmt]
            exact i2
          · refine b1.trans ?_
            rw [hmt]
            exact b2.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, MarkedTriple.BoundaryEquiv.refl _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (markedMap s s' c j hj) ∧
        MarkedTriple.BoundaryEquiv (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (markedMap s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := hrun 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.idx_unmatched_of_lt_idx_zero t ht)
        have hmi : markedMapTo s s' c 0 hj0 (c.idx 0) le_rfl = markedMap s s' c 0 hj0 :=
          markedMapTo_idx s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (markedMapTo s s' c 0 hj0 0 hz) := by
          rw [s'.ideal_zero, s.ideal_zero, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            markedMapTo_proj]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have hmap : MarkedTriple.BoundaryEquiv
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            MarkedTriple.BoundaryEquiv.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (markedMapTo s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              markedMapTo_proj]
          have hb0 : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have hb0s : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [hb0]
          refine hmap.trans ?_
          rw [hlist, ← hb0s, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨ihI, ihB⟩ := ih hnle
        have hidxlt : c.idx n < s.length := c.idx_lt n hn
        have hstr : c.idx n < c.idx (n + 1) := c.idx_strictMono n hn
        have descentField1 : s'.center n = (s.center (c.idx n)).comap (markedMap s s' c n hnle) := by
          have h0 := c.center_comap n hn
          rw [MarkedBlowupData.toMarkedSeq_center, MarkedBlowupData.toMarkedSeq_center] at h0
          exact h0
        have hsq : IsPullback (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr) (s'.map n)
            (s.map (c.idx n)) (markedMap s s' c n hnle) := by
          have h0 := c.isPullback_step n hn
          rw [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_blowupMap] at h0
          exact h0
        have hw := hsq.w
        have hexc : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr) := by
          rw [descentField1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have hblow : IsBlowup (s.map (c.idx n)) (s.center (c.idx n)) := s.isBlowup _ hidxlt
        have hb' : IsBlowup (s'.map n) (s'.center n) := s'.isBlowup n hn
        have hcart : IsEffectiveCartier ((s'.center n).comap (s'.map n)) := by
          unfold Hironaka.IsBlowup at hb'
          exact hb'.1
        have hstepI : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr) := by
          refine (hcart.pow m).eq_of_mul_eq_mul ?_
          have h1 := s'.ideal_succ n hn
          have h2 := s.ideal_succ (c.idx n) hidxlt
          simp only [exceptionalIdeal_eq] at h1 h2
          rw [h1, ihI, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.comap_mul_res,
            Scheme.IdealSheafData.comap_pow, ← hexc]
        have : AlgebraicGeometry.Flat (markedMap s s' c n hnle) := c.flat_map n hnle
        have := hN (c.idx n + 1) hidxlt
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (strictTransform (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr)
              = strictTransform (s'.map n) (s'.center n) (D.comap (markedMap s s' c n hnle)) := by
          intro D
          rw [comap_strictTransform_of_flat_of_isLocallyNoetherian (s.map (c.idx n))
            (markedMap s s' c n hnle) (s'.map n)
            (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr) hsq
            (s.center (c.idx n)) D hblow, ← descentField1]
        have hB2 : ((s.boundary (c.idx n)).map (fun D => D.comap (markedMap s s' c n hnle))).map
              (strictTransform (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (markedMapTo s s' c (n + 1) hj (c.idx n + 1) hstr)) := by
          rw [s.boundary_succ (c.idx n) hidxlt, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, exceptionalIdeal_eq, ← hexc]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : MarkedTriple.BoundaryEquiv (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (markedMap s s' c n hnle))).map
              (strictTransform (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.boundary_succ n hn, exceptionalIdeal_eq]
          exact MonomialStep.boundaryEquiv_append
            (MarkedTriple.BoundaryEquiv.map _ (strictTransform_of_top _ _) ihB)
            (MarkedTriple.BoundaryEquiv.refl _)
        obtain ⟨r1, r2⟩ := hrun (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) hstr
          (fun t ht ht2 => c.idx_unmatched_of_between n hj t (by omega) ht2)
        have hmi :
            markedMapTo s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = markedMap s s' c (n + 1) hj :=
          markedMapTo_idx s s' c (n + 1) hj
        constructor
        · refine hstepI.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [hB2, ← hmi]
          exact r2
  obtain ⟨hmI, hmB⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.topMap
      = (s.ideal (c.idx s'.length)).comap (markedMap s s' c s'.length le_rfl) :=
    eqToHom_comap (F := s.toMarkedSeq.toBlowupSeq.obj) (fun n => s.ideal n) c.idx_length
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.topMap)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (markedMap s s' c s'.length le_rfl)) :=
    eqToHom_comap_list (F := s.toMarkedSeq.toBlowupSeq.obj) (fun n => s.boundary n) c.idx_length
      (c.map s'.length le_rfl)
  exact ⟨hmI.trans e1.symm, boundaryEquiv_of_eq hmB e2⟩

end PullbackComparison

end Hironaka

end
