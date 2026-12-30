import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Saturation
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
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

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace BlowupData

theorem bdry_eq_map_transport_append {X : Scheme.{u}} (d : BlowupData X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.bdry L i = L.map (d.transport i) ++ d.bdry ([] : List X.IdealSheafData) i := by
  have h := d.bdry_append L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem support_transport_subset_of_support_mono {X : Scheme.{u}} (d : BlowupData X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (hstep : ∀ t, t < d.length →
      K (t + 1) = strictTransform (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((strictTransform (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((strictTransform (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.transport t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.transport s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.transport 0 D := by rw [h0, transport_zero]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases hstep n hlt with hh | hh
        · rw [hh, transport_succ]
          exact hsupp n hlt (d.transport n D) (K n) hle
        · rw [hh, transport_succ]
          intro y hy
          have h1 := support_strictTransform_subset_preimage (d.map n) (d.center n)
            (d.transport n D) hy
          have h2 := hle h1
          exact (one_le_orderAt_iff_mem_support ((K n).comap (d.map n)) y).1
            (le_trans ((one_le_orderAt_iff_mem_support (K n) _).2 h2)
              (orderAt_le_orderAt_comap (d.map n) (K n) y))
  exact key t ht

theorem support_transport_subset_support {X : Scheme.{u}} (d : BlowupData X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (hstep : ∀ t, t < d.length →
      K (t + 1) = strictTransform (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.transport t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine support_transport_subset_of_support_mono d D K h0 hstep ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := Hironaka.quasiCompact_strictTransformMorphism (d.map i) (d.center i) A
  have := Hironaka.quasiCompact_strictTransformMorphism (d.map i) (d.center i) B
  rw [support_strictTransform, support_strictTransform]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end BlowupData

namespace MaxContactStepTwo

private theorem maxContactIdeal_eq_top_of_coSupport_eq_empty (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : coSupport A m = ∅) : maxContactIdeal k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := coSupport_derivIdealSheafIter k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ coSupport (derivIdealSheafIter k p (m - 1) A) 1 := by
    refine (mem_coSupport_one_iff _ y).2 ?_
    rw [← maxContactIdeal_eq]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem prod_derivIdealSheafIter_pow_le_tuned (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : tuneExp μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => derivIdealSheafIter k p j A ^ c j) (List.range μ)).prod ≤
      tuned k p A μ := by
  unfold Hironaka.tuned Hironaka.tunedSheaf
  exact le_iSup
    (fun d : {e : ℕ → ℕ // tuneExp μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => derivIdealSheafIter k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem stalkIdeal_listProd_eq_top {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, stalkIdeal I x = ⊤) → stalkIdeal L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := stalkIdeal_pow (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, stalkIdeal_mul, h I (by simp),
        ih (fun J hJ => h J (by simp [hJ]))]
      simp

private theorem coSupport_tuned_eq_empty_of_coSupport_eq_empty (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : coSupport A μ = ∅) : coSupport (tuned k p A μ) (tuneExp μ) = ∅ := by
  have hE : 1 ≤ tuneExp μ := one_le_tuneExp μ
  have hmc : maxContactIdeal k p A μ = ⊤ :=
    maxContactIdeal_eq_top_of_coSupport_eq_empty k p A μ hμ hempty
  have hstalk : ∀ y : ↥P, stalkIdeal (derivIdealSheafIter k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← maxContactIdeal_eq, hmc]
    exact stalkIdeal_top y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then tuneExp μ else 0))
      = tuneExp μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => derivIdealSheafIter k p j A ^ (if j = μ - 1 then tuneExp μ else 0))
      (List.range μ)).prod ≤ tuned k p A μ :=
    prod_derivIdealSheafIter_pow_le_tuned k p A μ
      (fun j => if j = μ - 1 then tuneExp μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hprod : stalkIdeal (List.map
      (fun j => derivIdealSheafIter k p j A ^ (if j = μ - 1 then tuneExp μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine stalkIdeal_listProd_eq_top x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [stalkIdeal_pow]
    split_ifs with hjj
    · rw [hjj, hstalk x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := stalkIdeal_mono hle x
  rw [hprod] at hmono
  have htop : stalkIdeal (tuned k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ coSupport (tuned k p A μ) 1 :=
    coSupport_subset_coSupport_of_le (tuned k p A μ) hE hx
  have hxs : x ∈ (tuned k p A μ).support := (mem_coSupport_one_iff _ x).1 hx1
  exact ((mem_support_iff_stalkIdeal_ne_top _ x).1 hxs) htop

theorem isAdmissibleHypersurface_tuned (hstar : StarFacts.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hord : ∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : IsAdmissibleHypersurface k p A μ H) :
    IsAdmissibleHypersurface k p (tuned k p A μ) (tuneExp μ) H := by
  by_cases hne : (coSupport A μ).Nonempty
  · have hmax : MaxOrderEq A μ := ⟨(orderLE_iff A μ).2 hord, hne⟩
    have hcs : coSupport (tuned k p A μ) (tuneExp μ) = coSupport A μ :=
      (hstar.tuning.coSupport_tunedSheaf_eq_and_orderLE k P p A μ hμ hmax (tuneExp μ)
        (one_le_tuneExp μ)).1
    have hmi : maxContactIdeal k p (tuned k p A μ) (tuneExp μ) = maxContactIdeal k p A μ :=
      hstar.tuning.derivIdealSheafIter_pred_tunedSheaf k P p A μ hμ hmax (tuneExp μ)
        (one_le_tuneExp μ)
    intro x
    obtain ⟨U, hUaff, hxU, hcase⟩ := hH x
    refine ⟨U, hUaff, hxU, ?_⟩
    rcases hcase with ⟨hdisj, htop⟩ | ⟨n, c, j, hcoord, hmcc⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, hcoord, ?_⟩
      intro i
      rw [hmi]
      exact hmcc i
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcs : coSupport (tuned k p A μ) (tuneExp μ) = ∅ :=
      coSupport_tuned_eq_empty_of_coSupport_eq_empty k p A μ hμ hne
    have h1 : maxContactIdeal k p A μ = ⊤ :=
      maxContactIdeal_eq_top_of_coSupport_eq_empty k p A μ hμ hne
    have h2 : maxContactIdeal k p (tuned k p A μ) (tuneExp μ) = ⊤ :=
      maxContactIdeal_eq_top_of_coSupport_eq_empty k p (tuned k p A μ) (tuneExp μ)
        (one_le_tuneExp μ) hcs
    intro x
    obtain ⟨U, hUaff, hxU, hcase⟩ := hH x
    refine ⟨U, hUaff, hxU, ?_⟩
    rcases hcase with ⟨hdisj, htop⟩ | ⟨n, c, j, hcoord, hmcc⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, hcoord, ?_⟩
      intro i
      rw [h2, ← h1]
      exact hmcc i

theorem locallyOfFiniteType_proj_comp (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.structMap) := by
  have h := (hstar.valid_level S hV s.toMarkedSeq i hi).locallyOfFiniteType
  simp at h
  with_unfolding_all exact h

theorem smooth_proj_comp (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.structMap) := by
  have h := (hstar.valid_level S hV s.toMarkedSeq i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem trackedIdeal_eq_transport {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) (i : ℕ) :
    MaxContactBody.trackedIdeal s H i = s.toBlowupData.transport i H := by
  induction i with
  | zero =>
      rewrite [MaxContactBody.trackedIdeal_zero, BlowupData.transport_zero]
      rfl
  | succ n ih =>
      rewrite [MaxContactBody.trackedIdeal_succ, BlowupData.transport_succ, ih]
      rfl

theorem orderReduction_lemma15 (S : MarkedTriple.{u})
    (u : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : CoordinatesDef2 S.structMap [H]) :
    CoordinatesDef2 (u.proj 0 ≫ S.structMap) [MaxContactBody.trackedIdeal u H 0] := by
  have hproj : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := seq_lemma10 S.structMap u.isoZero [H] hH
  rw [MaxContactBody.trackedIdeal_zero u H, hproj]
  exact h

private theorem prod_map_range_succ_eq_apply_zero {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem support_pow_subset_support {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : stalkIdeal (A ^ e) x ≠ ⊤ := (mem_support_iff_stalkIdeal_ne_top (A ^ e) x).1 hx
  refine (mem_support_iff_stalkIdeal_ne_top A x).2 ?_
  intro htop
  exact hx' (by rw [stalkIdeal_pow, htop, ← Ideal.one_eq_top, one_pow])

private theorem pow_tuneExp_le_tuned (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ tuneExp μ ≤ tuned k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have hd0 : derivIdealSheafIter k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then tuneExp (n + 1) else 0)) = (n + 1) * tuneExp (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : tuneExp (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then tuneExp (n + 1) else 0) := by
    rw [hsum]
    calc tuneExp (n + 1) = 1 * tuneExp (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * tuneExp (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := prod_derivIdealSheafIter_pow_le_tuned k p A (n + 1)
    (fun j => if j = 0 then tuneExp (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      derivIdealSheafIter k p j A ^ (if j = 0 then tuneExp (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ tuneExp (n + 1) ≤
      (List.map (fun j => derivIdealSheafIter k p j A ^ (if j = 0 then tuneExp (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [prod_map_range_succ_eq_apply_zero
      (fun j => derivIdealSheafIter k p j A ^ (if j = 0 then tuneExp (n + 1) else 0)) hf n]
    simp [hd0]
  exact le_trans hA hle

theorem valid_callTriple (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hsnc : CoordinatesDef2 (s.proj s.length ≫ S.structMap)
      (extra ++ (s.boundary s.length).drop keep)) :
    (MaxContactStep.callTriple S s hft extra keep).Valid := by
  have hlev := hstar.valid_level S hV s.toMarkedSeq s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case locallyOfFiniteType =>
    rw [MaxContactStep.callTriple_structMap]
    exact hft
  case one_le_mult =>
    rw [MaxContactStep.callTriple_mult]
    exact one_le_tuneExp S.mult
  case quasiCompact =>
    have h := hlev.quasiCompact
    rw [MaxContactStep.callTriple_structMap]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [MaxContactStep.callTriple_structMap]
    exact smooth_proj_comp hstar S hV s s.length (le_refl s.length)
  case snc =>
    rw [MaxContactStep.callTriple_structMap, MaxContactStep.callTriple_boundary]
    exact hsnc
  case nonzeroOnComponents =>
    have hNZ := hlev.nonzeroOnComponents
    have hsupp : ((CallStep.tunedTop S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) :=
        smooth_proj_comp hstar S hV s s.length (le_refl s.length)
      have := hft
      have hpow := pow_tuneExp_le_tuned S.base (s.proj s.length ≫ S.structMap)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone hpow)
        (support_pow_subset_support (s.ideal s.length) (tuneExp S.mult))
    rw [CallStep.ideal_callTriple]
    unfold Hironaka.NonzeroOnComponents
    intro T hT hsub
    exact hNZ T hT (Set.Subset.trans hsub hsupp)

theorem isLocallyNoetherian_callSeq_obj (_hstar : StarFacts.{u}) (S : MarkedTriple.{u})
    (_hV : S.Valid) (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hft extra keep).Valid)
    (u : CallStep.CallSeq S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((BlowupData.ofSeq u.toBlowupSeq).obj i) := by
  have hi' : i ≤ u.toBlowupSeq.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toBlowupSeq.obj i) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toBlowupSeq.obj i))

abbrev remarkedSeq (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : CallStep.CallSeq S s hft extra keep)
    (hmk : (BlowupData.ofSeq u.toBlowupSeq).IsMarked (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    MarkedBlowupData (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (BlowupData.ofSeq u.toBlowupSeq).toMarkedData (s.proj s.length ≫ S.structMap)
    (s.ideal s.length) S.mult (s.boundary s.length) hmk

theorem valid_coverTriple (hstar : StarFacts.{u}) (P : ℕ → Prop) (T : MarkedTriple.{u})
    (h : MaxContactFunctor.Hyp P T) :
    (MaxContactStep.coverTriple T h.valid).Valid :=
  hstar.coverTriple_valid T h.valid h.orderLE
    (MaxContactStep.isGoodCover_coverData T h.valid
      (hstar.exists_goodCover T h.valid h.orderLE))

theorem orderAt_coverTriple_ideal_le (hstar : StarFacts.{u}) (P : ℕ → Prop) (T : MarkedTriple.{u})
    (h : MaxContactFunctor.Hyp P T) :
    ∀ x : ↥(MaxContactStep.coverTriple T h.valid).scheme,
      orderAt (MaxContactStep.coverTriple T h.valid).ideal x ≤
        ((MaxContactStep.coverTriple T h.valid).mult : ℕ∞) := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : MaxOrderEq T.ideal T.mult :=
    ⟨(orderLE_iff T.ideal T.mult).2 h.orderLE, h.coSupport_nonempty⟩
  have H := hstar.tuning.coSupport_tunedSheaf_eq_and_orderLE T.base T.scheme T.structMap T.ideal
    T.mult hμ hmax (tuneExp T.mult) (one_le_tuneExp T.mult)
  intro x
  exact (orderAt_comap T.base T.structMap (MaxContactStep.coverMap T h.valid)
    (MaxContactStep.tunedIdeal T h.valid) x).trans_le (H.2 _)

theorem isAdmissibleHypersurface_coverContact (hstar : StarFacts.{u}) (P : ℕ → Prop)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) :
    @IsAdmissibleHypersurface (MaxContactStep.coverTriple T h.valid).base _
      (MaxContactStep.coverTriple T h.valid).scheme
      (MaxContactStep.coverTriple T h.valid).structMap
      (valid_coverTriple hstar P T h).locallyOfFiniteType
      (MaxContactStep.coverTriple T h.valid).ideal
      (MaxContactStep.coverTriple T h.valid).mult
      (MaxContactStep.coverContact T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple T h.valid).structMap :=
    (valid_coverTriple hstar P T h).locallyOfFiniteType
  have key := hstar.coverContact_admissible T h.valid
    (MaxContactStep.isGoodCover_coverData T h.valid
      (hstar.exists_goodCover T h.valid h.orderLE))
  rw [MaxContactStep.coverTriple_mult]
  exact key

theorem orderReduction_lemma11 (hstar : StarFacts.{u}) (P : ℕ → Prop) (T : MarkedTriple.{u})
    (h : MaxContactFunctor.Hyp P T) :
    CoordinatesDef2 (MaxContactStep.coverTriple T h.valid).structMap
      [MaxContactStep.coverContact T h.valid] :=
  hstar.orderReductionField3 T h.valid
    (MaxContactStep.isGoodCover_coverData T h.valid
      (hstar.exists_goodCover T h.valid h.orderLE))

end MaxContactStepTwo

end Hironaka

end
