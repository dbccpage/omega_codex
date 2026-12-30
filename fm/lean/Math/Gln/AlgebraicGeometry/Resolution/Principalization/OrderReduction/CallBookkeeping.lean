import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem coSupport_comap_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    coSupport (J.comap e.hom) n = ⇑e.hom ⁻¹' coSupport J n :=
  coSupport_comap_iso e J n

namespace BlowupData

def transport {X : Scheme.{u}} (d : BlowupData X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => strictTransform (d.map j) (d.center j) J) i

@[simp] theorem transport_zero {X : Scheme.{u}} (d : BlowupData X) (D : X.IdealSheafData) :
    d.transport 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem transport_succ {X : Scheme.{u}} (d : BlowupData X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.transport (i + 1) D = strictTransform (d.map i) (d.center i) (d.transport i D) := rfl

theorem bdry_cons {X : Scheme.{u}} (d : BlowupData X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.bdry (D :: L) i = d.transport i D :: d.bdry L i := by
  induction i with
  | zero => simp [BlowupData.bdry_zero]
  | succ i ih => simp [BlowupData.bdry_succ, ih]

theorem bdry_append {X : Scheme.{u}} (d : BlowupData X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.bdry (L₁ ++ L₂) i = L₁.map (d.transport i) ++ d.bdry L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [BlowupData.bdry_cons, ih]

end BlowupData

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem cartier_exceptional_of_isBlowup {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : IsBlowup π J) : IsEffectiveCartier (exceptionalIdeal π J) := h.1

private theorem eq_of_exceptional_pow_mul_eq (s : MarkedBlowupData p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      exceptionalIdeal (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((cartier_exceptional_of_isBlowup (s.map i) (s.center i) (s.isBlowup i hi)).pow
    m).eq_of_mul_eq_mul (hA.trans hB.symm)

theorem ctrlIdeal_eq (s : MarkedBlowupData p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.ctrlIdeal I m i = s.ideal i :=
  (s.ctrlIdeal_bdry_eq (eq_of_exceptional_pow_mul_eq s) i hi).1

theorem bdry_eq (s : MarkedBlowupData p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.bdry E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [BlowupData.bdry_zero, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [BlowupData.bdry_succ, ih (le_of_lt hj), s.boundary_succ j hj]

end MarkedBlowupData

private theorem foldr_lcm_range'_ne_zero (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem one_le_tuneExp (m : ℕ) : 1 ≤ tuneExp m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (tuneExp_of_le_one h1).symm
  · have hl : lcmUpTo m ≠ 0 := by
      rw [lcmUpTo_eq]
      exact foldr_lcm_range'_ne_zero m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have hne : tuneExp m ≠ 0 := by
      rw [tuneExp_of_two_le h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace CallStep

def tunedTop (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  tuned S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult

theorem tunedTop_eq (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap)) :
    tunedTop S s hft =
      haveI := hft
      tuned S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult :=
  rfl

abbrev CallSeq (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  MarkedBlowupSeq (s.proj s.length ≫ S.structMap) (tunedTop S s hft) (tuneExp S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem callSeq_eq_callTriple_seq (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    CallSeq S s hft extra keep = (MaxContactStep.callTriple S s hft extra keep).Seq :=
  rfl

theorem structMap_callTriple (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactStep.callTriple S s hft extra keep).structMap = s.proj s.length ≫ S.structMap :=
  MaxContactStep.callTriple_structMap S s hft extra keep

theorem ideal_callTriple (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactStep.callTriple S s hft extra keep).ideal = tunedTop S s hft :=
  rfl

theorem orderAt_ideal_top_le (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), orderAt (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := hstar.orderAt_level_le S hV hO s.toMarkedSeq s.length
    (le_of_eq (MarkedBlowupData.toMarkedSeq_length s).symm)
  intro x
  exact h x

theorem maxOrderEq_ideal_top (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hne : (coSupport (s.ideal s.length) S.mult).Nonempty) :
    MaxOrderEq (s.ideal s.length) S.mult :=
  ⟨(orderLE_iff _ _).2 (orderAt_ideal_top_le hstar S hV hO s), hne⟩

theorem orderBounded_callTriple (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hft extra keep).Valid) :
    (MaxContactStep.callTriple S s hft extra keep).OrderBounded := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactStep.callTriple_structMap S s hft extra keep] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  have key : ∀ y : ↥(s.obj s.length),
      orderAt (tunedTop S s hft) y ≤ ((tuneExp S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : coSupport (s.ideal s.length) S.mult = ∅
    · have htuned : tunedTop S s hft = ⊤ :=
        tuned_eq_top_of_coSupport_eq_empty S.base (s.proj s.length ≫ S.structMap)
          (s.ideal s.length) hm hempty
      intro y
      rw [htuned, orderAt_top]
      exact zero_le
    · have hne : (coSupport (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
        maxOrderEq_ideal_top hstar S hV hO s hne
      have htune := hstar.tuning.coSupport_tunedSheaf_eq_and_orderLE S.base (s.obj s.length)
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult hm hmax
        (tuneExp S.mult) (one_le_tuneExp S.mult)
      have heq : tunedTop S s hft =
          tunedSheaf S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
            (tuneExp S.mult) :=
        tuned_eq S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (orderLE_iff _ _).1 htune.2 y
  intro x
  rw [ideal_callTriple S s hft extra keep, MaxContactStep.callTriple_mult S s hft extra keep]
  exact key x

private theorem idealSheafData_top_pow {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem dBalanced_callTriple (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hft extra keep).Valid) :
    (MaxContactStep.callTriple S s hft extra keep).DBalanced hVc.locallyOfFiniteType := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactStep.callTriple_structMap S s hft extra keep] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  have key : IsDBalanced S.base (s.proj s.length ≫ S.structMap) (tunedTop S s hft)
      (tuneExp S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | hge
    · have h1 : tuneExp S.mult = 1 := tuneExp_of_le_one (by omega)
      rw [h1]
      exact isDBalanced_one S.base (s.proj s.length ≫ S.structMap) (tunedTop S s hft)
    · rcases Set.eq_empty_or_nonempty (coSupport (s.ideal s.length) S.mult) with hempty | hne
      · have htop : tunedTop S s hft = ⊤ :=
          tuned_eq_top_of_coSupport_eq_empty S.base (s.proj s.length ≫ S.structMap)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine isDBalanced_of_pow_le S.base (s.proj s.length ≫ S.structMap) ?_
        intro i _
        rw [idealSheafData_top_pow]
        exact le_top
      · have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
          maxOrderEq_ideal_top hstar S hV hO s hne
        have hexp : tuneExp S.mult = (S.mult - 1) * lcmUpTo S.mult := tuneExp_of_two_le hge
        have h8 := hstar.tuning.derivIdealSheafIter_tunedSheaf_pow_le
        unfold Hironaka.DerivIterTunedSheafPowLeStatement at h8
        have hT8 := h8 S.base (s.obj s.length) (s.proj s.length ≫ S.structMap)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have hset : tunedTop S s hft =
            tunedSheaf S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
              ((S.mult - 1) * lcmUpTo S.mult) := by
          rw [← hexp]
          exact tuned_eq S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
        refine isDBalanced_of_pow_le S.base (s.proj s.length ≫ S.structMap) ?_
        intro i hi
        rw [hexp] at hi
        rw [hset, hexp]
        exact hT8 i hi
  exact key

theorem call_length_eq_zero (hstar : StarFacts.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : Principalization.{u}) (hspec : IsDivisorRedSpec P j A B)
    (S : MarkedTriple.{u}) (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (MaxContactStep.callTriple S s hft extra keep).dim)
    (hVc : (MaxContactStep.callTriple S s hft extra keep).Valid)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : coSupport (s.ideal s.length) S.mult = ∅) :
    (A (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactStep.callTriple_structMap S s hft extra keep] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  have htuned : tunedTop S s hft = ⊤ :=
    tuned_eq_top_of_coSupport_eq_empty S.base (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) hm hempty
  have hjb : j < (MaxContactStep.callTriple S s hft extra keep).boundary.length := by
    rw [MaxContactStep.callTriple_boundary S s hft extra keep]
    exact hj
  have h1 : (MaxContactStep.callTriple S s hft extra keep).ideal = ⊤ := by
    rw [ideal_callTriple S s hft extra keep]
    exact htuned
  have hcs : coSupport (MaxContactStep.callTriple S s hft extra keep).ideal
      (MaxContactStep.callTriple S s hft extra keep).mult = ∅ := by
    rw [h1, MaxContactStep.callTriple_mult S s hft extra keep]
    exact coSupport_top_eq_empty _ (one_le_tuneExp S.mult)
  exact hspec.trivial_of_coSupport_empty _ hVc hP
    (orderBounded_callTriple hstar S hV hm hO s hft extra keep hVc)
    (dBalanced_callTriple hstar S hV hm hO s hft extra keep hVc) hjb hcs

private theorem coSupport_ctrlIdeal_disjoint_transport (hstar : StarFacts.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupData X} (hmk : d.IsMarked p I m E)
    (D : X.IdealSheafData) (hD : coSupport I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      coSupport (d.ctrlIdeal I m i) m ∩ ((d.transport i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [BlowupData.ctrlIdeal_zero, BlowupData.transport_zero, coSupport_comap_of_iso,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have hih := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := BlowupData.pow_mul_ctrlIdeal_succ d I m i (hmk.divisible i hilt)
      have hsub := hstar.coSupport_le_preimage (d.map i) (d.center i) (d.isBlowup i hilt)
        (d.ctrlIdeal I m i) (d.ctrlIdeal I m (i + 1)) m heq (hmk.center_order i hilt)
      rw [BlowupData.transport_succ] at hx2
      have hmem : ⇑(d.map i) x ∈
          coSupport (d.ctrlIdeal I m i) m ∩ ((d.transport i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          support_strictTransform_subset_preimage (d.map i) (d.center i) (d.transport i D) hx2⟩
      rw [hih] at hmem
      simp at hmem

private theorem isMarked_boundary_swap (hstar : StarFacts.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : BlowupData X}
    (hmk : d.IsMarked p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, coSupport I m ∩ (D.support : Set ↥X) = ∅) :
    d.IsMarked p I m (L₂ ++ L₃) := by
  refine ⟨hmk.divisible, hmk.center_order, hmk.center_smooth, ?_⟩
  intro i hi
  have h1 := hmk.markedOrderReductionField1 i hi
  rw [BlowupData.bdry_append] at h1
  rw [BlowupData.bdry_append]
  refine CoordinatesDef1.append_disjoint (CoordinatesDef1.of_append h1) ?_
  intro D hD
  obtain ⟨D0, hD0, hDeq⟩ := List.mem_map.mp hD
  subst hDeq
  have hdis := coSupport_ctrlIdeal_disjoint_transport hstar hmk D0 (hsep D0 hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ coSupport (d.ctrlIdeal I m i) m := hmk.center_order i hi hx2
  have hmem : x ∈ coSupport (d.ctrlIdeal I m i) m ∩
      ((d.transport i D0).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem isMarked_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : BlowupData X) (hd : d.length = 0) :
    d.IsMarked p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem coSupport_ctrlIdeal_eq_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupSeq p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toBlowupSeq.length = 0)
    (hempty : coSupport I m = ∅) (hJ : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toBlowupSeq.length,
      coSupport ((BlowupData.ofSeq t.toBlowupSeq).ctrlIdeal I m i) m =
        coSupport (t.ideal i) n' := by
  have hJempty : coSupport J n' = ∅ := by
    rw [hJ]
    exact coSupport_top_eq_empty n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : coSupport ((BlowupData.ofSeq t.toBlowupSeq).ctrlIdeal I m 0) m = ∅ := by
    rw [BlowupData.ctrlIdeal_zero, coSupport_comap_of_iso, hempty, Set.preimage_empty]
  have h2 : coSupport (t.ideal 0) n' = ∅ := by
    rw [t.ideal_zero, coSupport_comap_of_iso, hJempty, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem isMarked_tuned_and_coSupport_eq (hstar : StarFacts.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : MaxOrderEq I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (hE₀ : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, coSupport I m ∩ (D.support : Set ↥X) = ∅)
    (t : MarkedBlowupSeq p (tuned k p I m) (tuneExp m) (L₁ ++ L₃)) :
    ∃ _hmk : (BlowupData.ofSeq t.toBlowupSeq).IsMarked p I m E₀,
      ∀ i ≤ t.toBlowupSeq.length,
        coSupport ((BlowupData.ofSeq t.toBlowupSeq).ctrlIdeal I m i) m =
          coSupport (t.ideal i) (tuneExp m) := by
  subst hE₀
  have h101 := hstar.tuning.isMarked_tuned_iff k X p I m hm hmax (L₁ ++ L₃)
    (BlowupData.ofSeq t.toBlowupSeq)
  have hmkW : (BlowupData.ofSeq t.toBlowupSeq).IsMarked p (tuned k p I m) (tuneExp m)
      (L₁ ++ L₃) := (MarkedBlowupData.ofMarkedSeq t).isMarked_self
  have hmkI : (BlowupData.ofSeq t.toBlowupSeq).IsMarked p I m (L₁ ++ L₃) := h101.1.mpr hmkW
  refine ⟨isMarked_boundary_swap hstar L₂ hmkI hsep, ?_⟩
  intro i hi
  have h2 := h101.2.1 hmkI i (by rw [BlowupData.ofSeq_length]; exact hi)
  have h3 : (BlowupData.ofSeq t.toBlowupSeq).ctrlIdeal (tuned k p I m) (tuneExp m) i =
      t.ideal i :=
    MarkedBlowupData.ctrlIdeal_eq_ideal (MarkedBlowupData.ofMarkedSeq t) i
      (by rw [MarkedBlowupData.ofMarkedSeq_length]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => coSupport Z (tuneExp m)) h3)

theorem callStep_eq_concat (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (j : ℕ) (hspec : IsDivisorRedSpec P j (A j) B)
    (rc : (S' : MarkedTriple.{u}) → S'.dim ≤ T.dim → ℕ → S'.Seq)
    (hrc : ∀ (S' : MarkedTriple.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : MarkedTriple.{u}) (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : (MaxContactStep.callTriple S s hft extra keep).dim ≤ T.dim)
    (hP : P (MaxContactStep.callTriple S s hft extra keep).dim)
    (hVc : (MaxContactStep.callTriple S s hft extra keep).Valid)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      coSupport (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ hmk :
        (BlowupData.ofSeq
            (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq).IsMarked
          (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length),
      MaxContactBody.callStep hinv T rc S s extra keep j =
          s.concat
            ((BlowupData.ofSeq
                (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq).toMarkedData
              (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
              (s.boundary s.length) hmk) hinv ∧
        ∀ i ≤ (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq.length,
          coSupport
              ((BlowupData.ofSeq
                  (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq).ctrlIdeal
                (s.ideal s.length) S.mult i) S.mult =
            coSupport ((A j (MaxContactStep.callTriple S s hft extra keep)).ideal i)
              (tuneExp S.mult) := by
  have hcall : MaxContactBody.callStep hinv T rc S s extra keep j =
      MaxContactBody.appendData hinv s
        (BlowupData.ofSeq (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq) := by
    rw [MaxContactStep.callStep_eq_appendData hinv T rc S s extra keep j hft hdim,
      hrc (MaxContactStep.callTriple S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactStep.callTriple_structMap S s hft extra keep] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  by_cases hempty : coSupport (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq.length = 0 :=
      call_length_eq_zero hstar P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have hJtop : (MaxContactStep.callTriple S s hft extra keep).ideal = ⊤ := by
      rw [ideal_callTriple S s hft extra keep]
      exact tuned_eq_top_of_coSupport_eq_empty S.base (s.proj s.length ≫ S.structMap)
        (s.ideal s.length) hm hempty
    have hmk : (BlowupData.ofSeq
        (A j (MaxContactStep.callTriple S s hft extra keep)).toBlowupSeq).IsMarked
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length) :=
      isMarked_of_length_eq_zero (s.proj s.length ≫ S.structMap) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((BlowupData.ofSeq_length _).trans hlen)
    exact ⟨hmk, hcall.trans (MaxContactStep.appendData_eq_concat hinv s _ hmk),
      coSupport_ctrlIdeal_eq_of_length_eq_zero
        (A j (MaxContactStep.callTriple S s hft extra keep))
        (s.ideal s.length) S.mult (tuneExp S.mult) hlen hempty hJtop
        (one_le_tuneExp S.mult)⟩
  · have hne : (coSupport (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
      maxOrderEq_ideal_top hstar S hV hO s hne
    obtain ⟨hmk, hcos⟩ := isMarked_tuned_and_coSupport_eq hstar (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (MaxContactStep.callTriple S s hft extra keep))
    exact ⟨hmk, hcall.trans (MaxContactStep.appendData_eq_concat hinv s _ hmk), hcos⟩

end CallStep

end Hironaka

end
