import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.BaseChangeSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderCompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCases
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem structMap_toMarkedSeq_eq_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E) (i : ℕ) :
    s.toMarkedSeq.toBlowupSeq.structMap i = s.proj i :=
  (s.proj_eq_structMap i).symm

theorem isPullbackSeq_congr_markedData (F : Principalization.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (IB : B.IdealSheafData) (mB : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (pQ₁ pQ₂ : Q ⟶ Spec (CommRingCat.of k₂)) (IQ₁ IQ₂ : Q.IdealSheafData) (mQ₁ mQ₂ : ℕ)
    (EQ₁ EQ₂ : List Q.IdealSheafData)
    (hp : pQ₁ = pQ₂) (hI : IQ₁ = IQ₂) (hm : mQ₁ = mQ₂) (hE : EQ₁ = EQ₂)
    (h : IsPullbackSeq q (F (MarkedTriple.mk k₂ Q pQ₁ IQ₁ mQ₁ EQ₁)).toBlowupSeq
        (F (MarkedTriple.mk k₁ B pB IB mB EB)).toBlowupSeq) :
    IsPullbackSeq q (F (MarkedTriple.mk k₂ Q pQ₂ IQ₂ mQ₂ EQ₂)).toBlowupSeq
      (F (MarkedTriple.mk k₁ B pB IB mB EB)).toBlowupSeq := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem isLocallyMonomialTriple_congr_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : MonomialStep.IsLocallyMonomialTriple (MarkedTriple.mk k X p₁ I₁ m₁ E₁)) :
    MonomialStep.IsLocallyMonomialTriple (MarkedTriple.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem BlowupData.ofSeq_toSeq_length {X : Scheme.{u}} (s : BlowupSeq X) :
    (BlowupData.ofSeq s).toSeq.length = s.length := by
  rw [BlowupData.toSeq_length]
  rfl

private theorem ofSeq_toSeq_obj {X : Scheme.{u}} (s : BlowupSeq X) (j : ℕ) :
    (BlowupData.ofSeq s).toSeq.obj j = s.obj j :=
  (BlowupData.toSeq_obj _ j).trans (BlowupData.ofSeq_obj s j)

private theorem le_length_of_le_toSeq {X : Scheme.{u}} (s : BlowupSeq X) {j : ℕ}
    (hj : j ≤ (BlowupData.ofSeq s).toSeq.length) : j ≤ s.length := by
  rw [BlowupData.ofSeq_toSeq_length] at hj
  exact hj

private theorem le_toSeq_of_le_length {X : Scheme.{u}} (s : BlowupSeq X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (BlowupData.ofSeq s).toSeq.length := by
  rw [BlowupData.ofSeq_toSeq_length]
  exact hj

theorem BlowupData.structMap_toSeq_ofSeq {X : Scheme.{u}} (t : BlowupSeq X) (j : ℕ) :
    (BlowupData.ofSeq t).toSeq.structMap j = t.structMap j :=
  (BlowupData.toSeq_structMap (BlowupData.ofSeq t) j).trans (BlowupData.ofSeq_proj t j)

namespace PullbackComparison

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSeq X'} {s : BlowupSeq X}

private def toDataMap (c : PullbackComparison φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupData.ofSeq s').toSeq.length) :
    (BlowupData.ofSeq s').toSeq.obj j ⟶ (BlowupData.ofSeq s).toSeq.obj (c.idx j) :=
  eqToHom (ofSeq_toSeq_obj s' j) ≫ c.map j (le_length_of_le_toSeq s' hj) ≫
    eqToHom (ofSeq_toSeq_obj s (c.idx j)).symm

private theorem toData_idx_length (c : PullbackComparison φ s' s) :
    c.idx (BlowupData.ofSeq s').toSeq.length = (BlowupData.ofSeq s).toSeq.length := by
  rw [BlowupData.ofSeq_toSeq_length s', BlowupData.ofSeq_toSeq_length s]
  exact c.idx_length

private theorem toData_idx_lt (c : PullbackComparison φ s' s) :
    ∀ j : ℕ, j < (BlowupData.ofSeq s').toSeq.length →
      c.idx j < (BlowupData.ofSeq s).toSeq.length := by
  intro j hj
  rw [BlowupData.ofSeq_toSeq_length] at hj
  rw [BlowupData.ofSeq_toSeq_length]
  exact c.idx_lt j hj

private theorem toData_idx_strictMono (c : PullbackComparison φ s' s) :
    ∀ j : ℕ, j < (BlowupData.ofSeq s').toSeq.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupData.ofSeq_toSeq_length] at hj
  exact c.idx_strictMono j hj

private theorem toDataMap_eq (c : PullbackComparison φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupData.ofSeq s').toSeq.length) :
    toDataMap c j hj = c.map j (le_length_of_le_toSeq s' hj) := by
  show 𝟙 (s'.obj j) ≫ c.map j (le_length_of_le_toSeq s' hj) ≫ 𝟙 (s.obj (c.idx j))
      = c.map j (le_length_of_le_toSeq s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem isPullback_congr {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem toData_isPullback (c : PullbackComparison φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (BlowupData.ofSeq s').toSeq.length),
      IsPullback (toDataMap c j hj) ((BlowupData.ofSeq s').toSeq.structMap j)
        ((BlowupData.ofSeq s).toSeq.structMap (c.idx j)) φ := by
  intro j hj
  exact isPullback_congr (toDataMap_eq c j hj).symm
    (BlowupData.structMap_toSeq_ofSeq s' j).symm
    (BlowupData.structMap_toSeq_ofSeq s (c.idx j)).symm rfl
    (c.isPullback j (le_length_of_le_toSeq s' hj))

private theorem ofSeq_down_eq {W : Scheme.{u}} (t : BlowupSeq W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupData.ofSeq t).down h = t.down h := by
  induction h with
  | refl =>
      have e1 : (BlowupData.ofSeq t).down (le_refl i) = 𝟙 ((BlowupData.ofSeq t).obj i) := by
        rw [BlowupData.down_refl]
      have e2 : t.down (le_refl i) = 𝟙 (t.obj i) := by
        rw [BlowupSeq.down_refl_eq_id]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have hmap : (BlowupData.ofSeq t).down (Nat.le_succ m) = t.blowupMap m :=
        (BlowupData.down_succ (BlowupData.ofSeq t) m).trans (BlowupData.ofSeq_map t m)
      have h1 : (BlowupData.ofSeq t).down (Nat.le_trans hm (Nat.le_succ m))
          = (BlowupData.ofSeq t).down (Nat.le_succ m) ≫ (BlowupData.ofSeq t).down hm :=
        (BlowupData.down_comp (BlowupData.ofSeq t) hm (Nat.le_succ m)).symm
      have h2a : (BlowupData.ofSeq t).down (Nat.le_succ m) ≫ (BlowupData.ofSeq t).down hm
          = t.blowupMap m ≫ (BlowupData.ofSeq t).down hm :=
        congrArg (fun f : t.obj (m + 1) ⟶ t.obj m => f ≫ (BlowupData.ofSeq t).down hm) hmap
      have h2b : t.blowupMap m ≫ (BlowupData.ofSeq t).down hm
          = t.blowupMap m ≫ t.down hm :=
        congrArg (fun g : t.obj m ⟶ t.obj i => t.blowupMap m ≫ g) ih
      have h3 : t.blowupMap m ≫ t.down hm = t.down (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [BlowupSeq.blowupMap_eq_down]
        exact BlowupSeq.down_trans t hm (Nat.le_succ m)
      exact h1.trans (h2a.trans (h2b.trans h3))

private theorem ofSeq_toSeq_down_eq {W : Scheme.{u}} (t : BlowupSeq W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupData.ofSeq t).toSeq.down h = t.down h :=
  (BlowupData.toSeq_down (BlowupData.ofSeq t) h).trans (ofSeq_down_eq t h)

private theorem ofSeq_toSeq_blowupMap_eq {W : Scheme.{u}} (t : BlowupSeq W) (i : ℕ) :
    (BlowupData.ofSeq t).toSeq.blowupMap i = t.blowupMap i :=
  (BlowupSeq.blowupMap_eq_down ((BlowupData.ofSeq t).toSeq) i).trans
    ((ofSeq_toSeq_down_eq t (Nat.le_succ i)).trans
      (BlowupSeq.blowupMap_eq_down t i).symm)

private theorem toData_step (c : PullbackComparison φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupData.ofSeq s').toSeq.length),
      (BlowupData.ofSeq s').toSeq.blowupMap j ≫ toDataMap c j (le_of_lt hj) =
        toDataMap c (j + 1) hj ≫
          (BlowupData.ofSeq s).toSeq.down (le_of_lt (toData_idx_strictMono c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [BlowupData.ofSeq_toSeq_length] at h
    exact h
  rw [toDataMap_eq c j (le_of_lt hj), toDataMap_eq c (j + 1) hj,
    ofSeq_toSeq_blowupMap_eq, ofSeq_toSeq_down_eq]
  exact c.step j hlt

private theorem eqToHom_sandwich {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem toData_center_comap (c : PullbackComparison φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupData.ofSeq s').toSeq.length),
      (BlowupData.ofSeq s').toSeq.center j =
        ((BlowupData.ofSeq s).toSeq.center (c.idx j)).comap (toDataMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupData.ofSeq_toSeq_length s'))
  have hmap : toDataMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eqToHom_sandwich (ofSeq_toSeq_obj s' j) (ofSeq_toSeq_obj s (c.idx j)).symm
      (c.map j (le_length_of_le_toSeq s' (le_of_lt hj)))
  rw [hmap]
  exact c.center_comap j hj'

private theorem toData_center_ne_top (c : PullbackComparison φ s' s) :
    ∀ j : ℕ, j < (BlowupData.ofSeq s').toSeq.length →
      (BlowupData.ofSeq s').toSeq.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupData.ofSeq_toSeq_length s'))
  exact c.center_ne_top j hj'

private theorem toData_omitted (c : PullbackComparison φ s' s) :
    ∀ i : ℕ, i < (BlowupData.ofSeq s).toSeq.length →
      (∀ j : ℕ, j < (BlowupData.ofSeq s').toSeq.length → c.idx j ≠ i) →
      ∀ z : ↥((BlowupData.ofSeq s).toSeq.obj i),
        z ∈ ((BlowupData.ofSeq s).toSeq.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((BlowupData.ofSeq s).toSeq.structMap i).base z := by
  intro i hi hmiss z hz x'
  have hi' : i < s.length := by
    rw [BlowupData.ofSeq_toSeq_length] at hi
    exact hi
  have hmiss' : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine hmiss j ?_
    rw [BlowupData.ofSeq_toSeq_length]
    exact hj
  have h := c.omitted i hi' hmiss' z hz x'
  rw [BlowupData.structMap_toSeq_ofSeq s i]
  exact h

def toData (c : PullbackComparison φ s' s) :
    PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq where
  idx := c.idx
  map := toDataMap c
  idx_length := toData_idx_length c
  idx_lt := toData_idx_lt c
  idx_strictMono := toData_idx_strictMono c
  isPullback := toData_isPullback c
  step := toData_step c
  center_comap := toData_center_comap c
  center_ne_top := toData_center_ne_top c
  omitted := toData_omitted c

private def ofDataMap
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  eqToHom (ofSeq_toSeq_obj s' j).symm ≫ c.map j (le_toSeq_of_le_length s' hj) ≫
    eqToHom (ofSeq_toSeq_obj s (c.idx j))

private theorem ofData_idx_length
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    c.idx s'.length = s.length := by
  have h := c.idx_length
  rw [BlowupData.ofSeq_toSeq_length s', BlowupData.ofSeq_toSeq_length s] at h
  exact h

private theorem ofData_idx_lt
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (BlowupData.ofSeq s').toSeq.length := by
    rw [BlowupData.ofSeq_toSeq_length]
    exact hj
  have h := c.idx_lt j hj'
  rw [BlowupData.ofSeq_toSeq_length] at h
  exact h

private theorem ofData_idx_strictMono
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.idx_strictMono j ?_
  rw [BlowupData.ofSeq_toSeq_length]
  exact hj

private theorem ofDataMap_eq
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq)
    (j : ℕ) (hj : j ≤ s'.length) :
    ofDataMap c j hj = c.map j (le_toSeq_of_le_length s' hj) :=
  eqToHom_sandwich (ofSeq_toSeq_obj s' j).symm (ofSeq_toSeq_obj s (c.idx j))
    (c.map j (le_toSeq_of_le_length s' hj))

private theorem ofData_isPullback
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (ofDataMap c j hj) (s'.structMap j) (s.structMap (c.idx j)) φ := by
  intro j hj
  exact isPullback_congr (ofDataMap_eq c j hj).symm (BlowupData.structMap_toSeq_ofSeq s' j)
    (BlowupData.structMap_toSeq_ofSeq s (c.idx j)) rfl
    (c.isPullback j (le_toSeq_of_le_length s' hj))

private theorem ofData_step
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.blowupMap j ≫ ofDataMap c j (le_of_lt hj) =
        ofDataMap c (j + 1) hj ≫ s.down (le_of_lt (ofData_idx_strictMono c j hj)) := by
  intro j hj
  have hj' : j < (BlowupData.ofSeq s').toSeq.length := by
    rw [BlowupData.ofSeq_toSeq_length]
    exact hj
  have key := c.step j hj'
  rw [ofSeq_toSeq_blowupMap_eq, ofSeq_toSeq_down_eq] at key
  rw [ofDataMap_eq c j (le_of_lt hj), ofDataMap_eq c (j + 1) hj]
  exact key

private theorem ofData_center_comap
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (ofDataMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (BlowupData.ofSeq s').toSeq.length := by
    rw [BlowupData.ofSeq_toSeq_length]
    exact hj
  have hmap : ofDataMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eqToHom_sandwich (ofSeq_toSeq_obj s' j).symm (ofSeq_toSeq_obj s (c.idx j))
      (c.map j (le_toSeq_of_le_length s' (le_of_lt hj)))
  rw [hmap]
  exact c.center_comap j hj'

private theorem ofData_center_ne_top
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (BlowupData.ofSeq s').toSeq.length := by
    rw [BlowupData.ofSeq_toSeq_length]
    exact hj
  exact c.center_ne_top j hj'

private theorem ofData_omitted
    (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.obj i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structMap i).base z := by
  intro i hi hmiss z hz x'
  have hi' : i < (BlowupData.ofSeq s).toSeq.length := by
    rw [BlowupData.ofSeq_toSeq_length]
    exact hi
  have hmiss' : ∀ j : ℕ, j < (BlowupData.ofSeq s').toSeq.length → c.idx j ≠ i := by
    intro j hj
    refine hmiss j ?_
    rw [BlowupData.ofSeq_toSeq_length] at hj
    exact hj
  have h := c.omitted i hi' hmiss' z hz x'
  rw [BlowupData.structMap_toSeq_ofSeq s i] at h
  exact h

def ofData (c : PullbackComparison φ (BlowupData.ofSeq s').toSeq (BlowupData.ofSeq s).toSeq) :
    PullbackComparison φ s' s where
  idx := c.idx
  map := ofDataMap c
  idx_length := ofData_idx_length c
  idx_lt := ofData_idx_lt c
  idx_strictMono := ofData_idx_strictMono c
  isPullback := ofData_isPullback c
  step := ofData_step c
  center_comap := ofData_center_comap c
  center_ne_top := ofData_center_ne_top c
  omitted := ofData_omitted c

end PullbackComparison

end Hironaka

end
