import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCPrependHypersurface
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContactTransport
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoSupportStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverContactGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SeqOrderBound
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace OrderRed

def ValidSmoothPullback : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structMap = q → (T.pullbackAlong Y q h).Valid

theorem validSmoothPullback_iff :
    ValidSmoothPullback.{u} ↔
      ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.structMap = q → (T.pullbackAlong Y q h).Valid :=
  Iff.rfl

theorem CorrectnessInputs.validSmoothPullback (ci : CorrectnessInputs.{u}) :
    ValidSmoothPullback.{u} :=
  ci.valid_pullbackAlong

end OrderRed

namespace MaxContactStep

private theorem support_of_pow_subset {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [mem_support_iff_stalkIdeal_ne_top] at hx ⊢
  intro hI
  refine hx ?_
  rw [stalkIdeal_pow, hI, Ideal.top_pow]

private theorem prod_pow_ite_eq_last {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem exists_pow_le_tunedSheaf (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ tunedSheaf k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨derivIdealSheafIter k p n I, le_derivIdealSheafIter k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := prod_pow_derivIdealSheafIter_le_tunedSheaf k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [prod_pow_ite_eq_last] at h
  exact h

theorem tunedIdeal_eq_tuned (T : MarkedTriple.{u}) (hv : T.Valid)
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] :
    tunedIdeal T hv = Hironaka.tuned T.base T.structMap T.ideal T.mult :=
  rfl

theorem nonzeroOnComponents_tunedIdeal (T : MarkedTriple.{u}) (hv : T.Valid) :
    NonzeroOnComponents (tunedIdeal T hv) := by
  have := hv.locallyOfFiniteType
  obtain ⟨J, hIJ, hJ⟩ :=
    exists_pow_le_tunedSheaf T.base T.structMap T.ideal T.mult (tuneExp T.mult) hv.one_le_mult
  have hle : J ^ tuneExp T.mult ≤ tunedIdeal T hv := by
    rw [tunedIdeal_eq_tuned T hv, tuned_eq]
    exact hJ
  have hnz := hv.nonzeroOnComponents
  rw [nonzeroOnComponents_iff] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := support_of_pow_subset J (tuneExp T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem orderAt_tunedIdeal_le (htf : TuningFacts.{u}) (T : MarkedTriple.{u}) (hv : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    orderAt (tunedIdeal T hv) x ≤ ((tuneMult T : ℕ) : ℕ∞) := by
  have := hv.locallyOfFiniteType
  have := hv.charZero
  have := hv.smooth
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · have htop : tunedIdeal T hv = ⊤ := by
      rw [tunedIdeal_eq_tuned T hv]
      exact tuned_eq_top_of_coSupport_eq_empty T.base T.structMap T.ideal hv.one_le_mult hemp
    rw [htop, orderAt_top]
    simp
  · have hmax : MaxOrderEq T.ideal T.mult :=
      ⟨(orderLE_iff T.ideal T.mult).2 hord, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.coSupport_tunedSheaf_eq_and_orderLE.orderLE T.base T.scheme T.structMap
      T.ideal T.mult hv.one_le_mult hmax (tuneExp T.mult) (one_le_tuneExp T.mult)
    rw [orderLE_iff] at hLE
    have h2 : tunedIdeal T hv = tunedSheaf T.base T.structMap T.ideal T.mult (tuneExp T.mult) := by
      rw [tunedIdeal_eq_tuned T hv, tuned_eq]
    rw [h2]
    exact hLE x

theorem valid_coverTriple_of_validSmoothPullback (hpb : OrderRed.ValidSmoothPullback.{u})
    (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (coverData T hv) hv.locallyOfFiniteType
      (tunedIdeal T hv) (tuneMult T)) :
    (coverTriple T hv).Valid := by
  have hvt := StarCover.valid_tunedTriple T hv (nonzeroOnComponents_tunedIdeal T hv)
  have hqc := StarCover.quasiCompact_coverMap_comp T hv hgood
  rw [StarCover.coverTriple_eq_pullbackAlong T hv]
  exact @hpb (StarCover.tunedTriple T hv) hvt (coverData T hv).total
    (coverMap T hv ≫ T.structMap) (coverMap T hv) (MaxContactStep.instSmoothCoverMap T hv) hqc rfl

theorem isSmoothDivisor_coverContact (_hpb : OrderRed.ValidSmoothPullback.{u})
    (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (coverData T hv) hv.locallyOfFiniteType
      (tunedIdeal T hv) (tuneMult T)) :
    IsSmoothDivisor (coverTriple T hv).structMap (coverContact T hv) := by
  refine Hironaka.isSmoothDivisor_of_chartAt (coverContact T hv) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, _hinj, hnone, hsome⟩ :=
    (CoverContactGeom.orderReduction_lemma8 T hv hgood x).exists_chart
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end MaxContactStep

namespace OrderRed

theorem starFacts_of_tuningFacts (htf : TuningFacts.{u}) (hdim : SeqDimBound.{u})
    (hpb : ValidSmoothPullback.{u}) : StarFacts.{u} := by
  refine
    { strictTransform_admissible := ?_
      coSupport_le_preimage := ?_
      schemeDim_level_le := ?_
      exists_goodCover := ?_
      orderReductionField4 := ?_
      valid_level := ?_
      orderAt_level_le := ?_
      coverTriple_dim_le := ?_
      coverTriple_valid := ?_
      coverContact_admissible := ?_
      orderReductionField3 := ?_
      tuning := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E hZ hπ A A₁ μ hμ hordA hsupp htr H hH
    exact Hironaka.isAdmissibleHypersurface_strictTransform k p π Z E hZ hπ A A₁ μ hμ hordA
      hsupp htr H hH
  · intro X X₁ π Z hπ A A₁ μ htr hsupp
    exact Hironaka.Correctness.coSupport_subset_preimage_coSupport π Z hπ A A₁ μ htr hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T hv hord
    exact StarCover.exists_isGoodCover T hv (MaxContactStep.orderAt_tunedIdeal_le htf T hv hord)
  · intro k _ P p _ Z H N _hsmZ hsnc hZN hHZ
    exact Hironaka.coordinates_lemma7 p Z H N hsnc hZN hHZ
  · intro T hT s i hi
    exact MarkedTriple.Valid.level effectiveCartierNoComponent hT s i hi
  · intro T hT hord s i hi x
    exact Hironaka.orderAt_level_le T hT hord s i hi x
  · intro T hv
    exact StarCover.coverTriple_dim_le T hv
  · intro T hv _hord hgood
    exact MaxContactStep.valid_coverTriple_of_validSmoothPullback hpb T hv hgood
  · intro T hv hgood _
    exact CoverContactGeom.coverContact_isAdmissible T hv hgood
  · intro T hv hgood
    exact CoverContactGeom.orderReduction_lemma12 T hv hgood
      (MaxContactStep.isSmoothDivisor_coverContact hpb T hv hgood)

theorem starFacts_of_correctnessInputs (htf : TuningFacts.{u}) (hdim : SeqDimBound.{u})
    (ci : CorrectnessInputs.{u}) : StarFacts.{u} :=
  starFacts_of_tuningFacts htf hdim (CorrectnessInputs.validSmoothPullback ci)

end OrderRed

end Hironaka

end
