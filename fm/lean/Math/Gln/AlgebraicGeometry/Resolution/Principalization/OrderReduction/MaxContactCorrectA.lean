import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem coSupport_eq_empty_of_comap_eq_empty {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : coSupport (J.comap f) μ = ∅) : coSupport J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ coSupport (J.comap f) μ := by
    rw [mem_coSupport_iff]
    exact le_trans ((mem_coSupport_iff J μ (f.base y)).mp hx)
      (orderAt_le_orderAt_comap f J y)
  rw [h] at hmem
  simp at hmem

theorem ne_top_of_comap_ne_top {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro hJ
  apply h
  subst hJ
  simp

namespace MaxContactFunctor

theorem Hyp.trim {P : ℕ → Prop} {T : MarkedTriple.{u}} (h : Hyp P T)
    {hinv : IsoInvariance.{u}} {A : ℕ → Principalization.{u}} {B : Principalization.{u}}
    (hd : DescentFacts hinv P A B) : Hyp P (MaxContactBody.trim T) := by
  refine ⟨?_, ?_, ?_, hd.valid_trim T h.valid⟩
  · have hdim := h.dim_prop
    rwa [← MaxContactBody.trim_dim T] at hdim
  · intro x
    exact h.orderLE x
  · exact h.coSupport_nonempty

section

variable (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
  (B : Principalization.{u})

theorem tuning_compare (hd : DescentFacts hinv P A B) (T : MarkedTriple.{u}) (h : Hyp P T)
    (d : BlowupData T.scheme) :
    (d.IsMarked T.structMap T.ideal T.mult T.boundary ↔
      d.IsMarked T.structMap (MaxContactStep.tunedIdeal T h.valid)
        (MaxContactStep.tuneMult T) T.boundary) ∧
    (d.IsMarked T.structMap T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        coSupport (d.ctrlIdeal (MaxContactStep.tunedIdeal T h.valid)
            (MaxContactStep.tuneMult T) i) (MaxContactStep.tuneMult T) =
          coSupport (d.ctrlIdeal T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.locallyOfFiniteType
  have h2 := hd.tuning
  unfold IsMarkedTunedIffStatement at h2
  have key := h2 T.base T.scheme T.structMap T.ideal T.mult h.valid.one_le_mult
    ⟨(orderLE_iff T.ideal T.mult).mpr h.orderLE, h.coSupport_nonempty⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem exists_blowupData_mainFunctor (hstar : StarFacts hinv P A)
    (hd : DescentFacts hinv P A B) (T : MarkedTriple.{u}) (h : Hyp P T) :
    ∃ (d : BlowupData T.scheme)
      (hm : d.IsMarked T.structMap T.ideal T.mult T.boundary),
      IsStrictPullbackSeq
          (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trim hd).valid)
          (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trim hd).valid hinv
            (lowerFamily A (MaxContactBody.trim T))).toBlowupData.toSeq
          d.toSeq ∧
        mainFunctor hinv A T =
          (d.toMarkedData T.structMap T.ideal T.mult T.boundary hm).toMarkedSeq := by
  obtain ⟨d0, hpb0⟩ := hstar.descends (MaxContactBody.trim T) (h.trim hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : BlowupData (MaxContactBody.trim T).scheme,
        MaxContactBody.descend (MaxContactBody.trim T)
            (MaxContactStep.coverTriple (MaxContactBody.trim T) (h.trim hd).valid)
            (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trim hd).valid)
            (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trim hd).valid hinv
              (lowerFamily A (MaxContactBody.trim T))) = some e :=
    MaxContactStep.exists_descend_eq_some _ _ ⟨d0, hpb0⟩
  have hpb : IsStrictPullbackSeq
      (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trim hd).valid)
      (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trim hd).valid hinv
        (lowerFamily A (MaxContactBody.trim T))).toBlowupData.toSeq d.toSeq :=
    MaxContactStep.isStrictPullbackSeq_of_descend_eq_some _ _ hdesc
  have hm0 : d.IsMarked (MaxContactBody.trim T).structMap
      (MaxContactStep.tunedIdeal (MaxContactBody.trim T) (h.trim hd).valid)
      (MaxContactStep.tuneMult (MaxContactBody.trim T))
      (MaxContactBody.trim T).boundary :=
    hd.isMarked (MaxContactBody.trim T) (h.trim hd) d hpb
  have hm1 : d.IsMarked T.structMap T.ideal T.mult (MaxContactBody.trim T).boundary :=
    ((tuning_compare hinv P A B hd (MaxContactBody.trim T) (h.trim hd) d).1).mpr hm0
  have hm : d.IsMarked T.structMap T.ideal T.mult T.boundary :=
    hd.isMarked_of_trim T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact MaxContactStep.body_eq_toMarkedSeq hinv T (lowerFamily A T) h.valid
    h.coSupport_ne_empty (h.trim hd).valid d hdesc hm

theorem mainFunctor_length_eq_zero (T : MarkedTriple.{u}) (hv : T.Valid) (_hdim : P T.dim)
    (_hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : coSupport T.ideal T.mult = ∅) :
    (mainFunctor hinv A T).length = 0 := by
  have h1 : MaxContactBody.body hinv T (lowerFamily A T) = MaxContactBody.emptySeq T :=
    MaxContactBody.body_of_coSupport_eq_empty hinv T (lowerFamily A T) hv hemp
  rw [mainFunctor_apply, h1, MaxContactStep.emptySeq_length]

theorem center_support_nonempty (hstar : StarFacts hinv P A) (hd : DescentFacts hinv P A B)
    (T : MarkedTriple.{u}) (hv : T.Valid) (hdim : P T.dim)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (mainFunctor hinv A T).length) :
    (↑((mainFunctor hinv A T).center i).support :
      Set ↥((mainFunctor hinv A T).obj i)).Nonempty := by
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · exfalso
    have hb : mainFunctor hinv A T = MaxContactBody.emptySeq T :=
      MaxContactBody.body_of_coSupport_eq_empty hinv T (lowerFamily A T) hv hemp
    rw [hb, MaxContactStep.emptySeq_length] at hi
    exact Nat.not_lt_zero i hi
  · have h : Hyp P T := ⟨hdim, hord, Set.nonempty_iff_ne_empty.mpr hemp, hv⟩
    obtain ⟨d, hm, hpb, heq⟩ := exists_blowupData_mainFunctor hinv P A B hstar hd T h
    have hstarseq : ∀ j : ℕ,
        j < (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trim hd).valid hinv
              (lowerFamily A (MaxContactBody.trim T))).toBlowupData.toSeq.length →
        (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trim hd).valid hinv
              (lowerFamily A (MaxContactBody.trim T))).toBlowupData.toSeq.center j ≠ ⊤ := by
      intro j hj
      rw [BlowupData.toSeq_length] at hj
      exact hstar.center_ne_top (MaxContactBody.trim T) (h.trim hd) j hj
    have hdseq := hpb.center_ne_top_of_center_ne_top hstarseq
    rw [heq] at hi ⊢
    rw [BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq] at hi ⊢
    exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mpr (hdseq i hi)

private theorem coSupport_ctrlIdeal_eq_empty_of_descent {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (hflat : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupData X}
    (t : MarkedBlowupData q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hdiv : ∀ i < d.length, ∃ Bb,
      exceptionalIdeal (d.map i) (d.center i) ^ m * Bb = (d.ctrlIdeal I m i).comap (d.map i))
    (hres : coSupport (t.ideal t.length) m = ∅) :
    coSupport (d.ctrlIdeal I m d.length) m = ∅ := by
  have := hflat
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.pbMap D t.length le_rfl) :=
    MarkedBlowupData.surjective_pbMap t D t.length le_rfl
  have hid : t.ideal t.length
      = (d.ctrlIdeal I m t.length).comap (t.pbMap D t.length le_rfl) :=
    MarkedBlowupData.pbMap_ideal t D hdiv t.length le_rfl
  have hlen : t.length = d.length := MarkedBlowupData.length_eq_of_pbData t D
  have h0 : coSupport ((d.ctrlIdeal I m t.length).comap (t.pbMap D t.length le_rfl)) m = ∅ := by
    rw [← hid]
    exact hres
  have h1 := coSupport_eq_empty_of_comap_eq_empty (t.pbMap D t.length le_rfl)
    (d.ctrlIdeal I m t.length) m h0
  rwa [hlen] at h1

theorem mainFunctor_resolves (hstar : StarFacts hinv P A) (hd : DescentFacts hinv P A B)
    (T : MarkedTriple.{u}) (hv : T.Valid) (hdim : P T.dim)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) :
    (mainFunctor hinv A T).Resolves := by
  rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq]
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · have h1 : MaxContactBody.body hinv T (lowerFamily A T) = MaxContactBody.emptySeq T :=
      MaxContactBody.body_of_coSupport_eq_empty hinv T (lowerFamily A T) hv hemp
    rw [mainFunctor_apply, h1, MaxContactStep.emptySeq_length, MarkedBlowupSeq.ideal_zero,
      hinv.coSupport_comap, hemp, Set.preimage_empty]
  · have h : Hyp P T := ⟨hdim, hord, Set.nonempty_iff_ne_empty.mpr hemp, hv⟩
    have h' : Hyp P (MaxContactBody.trim T) := h.trim hd
    obtain ⟨d, hm, hpb, heq⟩ := exists_blowupData_mainFunctor hinv P A B hstar hd T h
    rw [heq]
    simp only [MarkedBlowupData.toMarkedSeq_ideal, MarkedBlowupData.toMarkedSeq_length,
      BlowupData.toMarkedData_ideal, BlowupData.toMarkedData_length]
    have hm0 : d.IsMarked (MaxContactBody.trim T).structMap
        (MaxContactStep.tunedIdeal (MaxContactBody.trim T) h'.valid)
        (MaxContactStep.tuneMult (MaxContactBody.trim T))
        (MaxContactBody.trim T).boundary :=
      hd.isMarked (MaxContactBody.trim T) h' d hpb
    have htc := (tuning_compare hinv P A B hd (MaxContactBody.trim T) h' d).2
      ((tuning_compare hinv P A B hd (MaxContactBody.trim T) h' d).1.mpr hm0) d.length le_rfl
    have D : StrictPullbackSeq (MaxContactStep.coverMap (MaxContactBody.trim T) h'.valid)
        (MaxContactStep.coverSeq (MaxContactBody.trim T) h'.valid hinv
          (lowerFamily A (MaxContactBody.trim T))).toMarkedSeq.toBlowupSeq d.toSeq := by
      rw [MarkedBlowupData.toMarkedSeq_toBlowupSeq]
      exact hpb.toStrictPullbackSeq
    have key : coSupport (d.ctrlIdeal
        (MaxContactStep.tunedIdeal (MaxContactBody.trim T) h'.valid)
        (MaxContactStep.tuneMult (MaxContactBody.trim T)) d.length)
        (MaxContactStep.tuneMult (MaxContactBody.trim T)) = ∅ :=
      coSupport_ctrlIdeal_eq_empty_of_descent (hd.flat_coverMap (MaxContactBody.trim T) h')
        (hd.surjective_coverMap (MaxContactBody.trim T) h')
        (I := MaxContactStep.tunedIdeal (MaxContactBody.trim T) h'.valid)
        (m := MaxContactStep.tuneMult (MaxContactBody.trim T))
        (E := (MaxContactBody.trim T).boundary) (d := d)
        (MaxContactStep.coverSeq (MaxContactBody.trim T) h'.valid hinv
          (lowerFamily A (MaxContactBody.trim T)))
        D hm0.divisible (hstar.resolves (MaxContactBody.trim T) h')
    exact htc.symm.trans key

theorem orderAt_le_mult (hd : DescentFacts hinv P A B) (T : MarkedTriple.{u}) (hv : T.Valid)
    (_hdim : P T.dim) (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (mainFunctor hinv A T).length)
    (x : ↥((mainFunctor hinv A T).obj i)) :
    orderAt ((mainFunctor hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T hv hord (mainFunctor hinv A T) i hi x

end

end MaxContactFunctor

end Hironaka
