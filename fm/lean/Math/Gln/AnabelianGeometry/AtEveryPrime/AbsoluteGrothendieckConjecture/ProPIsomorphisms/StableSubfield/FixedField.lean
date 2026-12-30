import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.FixedField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.CuspPlaces

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (R : IntermediateField (Qb p) T.KK)

def stableSubfieldFixedAtEveryPrime : IntermediateField (Qb p) (T.M ⊤) := R.comap ((T.M ⊤).val.restrictScalars (Qb p))

def stableSubfieldFixedInclusionAtEveryPrime : stableSubfieldFixedAtEveryPrime T R →+* R :=
  ((algebraMap (T.M ⊤) T.KK).comp (algebraMap (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤))).codRestrict R fun z => z.2

theorem exists_transcendental_mem_stableSubfieldFixed_atEveryPrime (hE : T.E = ⊤) (hst : ∀ d, ∀ z ∈ R, lnAAtEveryPrime T hE d z ∈ R)
    (hne : ∃ d, ¬ ∀ z ∈ R, lnAAtEveryPrime T hE d z = z) : ∃ y : T.M ⊤, Transcendental (Qb p) y ∧ y ∈ stableSubfieldFixedAtEveryPrime T R := by
  obtain ⟨a, ha⟩ := exists_action_on_stable_intermediateField R (lnAAtEveryPrime T hE) hst
  obtain ⟨d, hd⟩ := hne
  obtain ⟨x, hx⟩ : ∃ x : R, Transcendental (Qb p) x := by
    by_contra hc
    refine hd fun z hz => ?_
    have h1 : IsAlgebraic (Qb p) (⟨z, hz⟩ : R) := not_not.1 fun k => hc ⟨_, k⟩
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) _
      (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible h1.isIntegral))
    rw [show z = algebraMap (Qb p) T.KK c from (congrArg Subtype.val hc).symm, lineAction_algebraMap_atEveryPrime]
  obtain ⟨N, n1, n2⟩ := exists_isOpen_lineAction_fixed_atEveryPrime T hE x
  obtain ⟨y, y1, y2⟩ := E3.e3_fixed_tr a x hx (finite_orbit_of_open_subgroup_fixes a x N n1 fun d hd => Subtype.ext ((ha _ _).trans (n2 d hd)))
  refine ⟨⟨y, (mem_fixedField_iff_lineAction_atEveryPrime T hE ⊤ _).2 fun d _ => (ha _ _).symm.trans (congrArg Subtype.val (y2 d))⟩, fun k => y1 ?_, y.2⟩
  exact (isAlgebraic_algHom_iff R.val Subtype.val_injective).1 (k.algHom ((T.M ⊤).val.restrictScalars (Qb p)))

theorem finiteDimensional_of_faithful_stableSubfield_atEveryPrime (hE : T.E = ⊤) (hfa : ∀ d, (∀ z ∈ R, lnAAtEveryPrime T hE d z = z) → d = 1)
    [FiniteDimensional (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤)] : FiniteDimensional R T.KK := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := stableSubfieldFixedAtEveryPrime T R) (M := T.M ⊤)
  let L := IntermediateField.adjoin R (Set.range fun i => (s i : T.KK))
  have hL : FiniteDimensional R L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact IsIntegral.map_of_comp_eq (stableSubfieldFixedInclusionAtEveryPrime T R) (algebraMap (T.M ⊤) T.KK) rfl (Algebra.IsIntegral.isIntegral (s i)))
  have hR : ∀ z ∈ R, z ∈ L := fun z hz => L.algebraMap_mem ⟨z, hz⟩
  have key : ∀ u ∈ Submodule.span (stableSubfieldFixedAtEveryPrime T R) (Set.range s), (u : T.KK) ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | zero => exact L.zero_mem
    | add a b _ _ k1 k2 => exact L.add_mem k1 k2
    | smul r a _ k => exact L.mul_mem (hR _ r.2) k
  have ht : L = ⊤ := eq_top_iff.2 fun z _ => mem_subfield_of_faithful_action_atEveryPrime T hE L.toSubfield
    (fun z hz => key ⟨z, hz⟩ (hs ▸ Submodule.mem_top)) (fun d hd => hfa d fun z hz => hd z (hR z hz)) z
  rw [ht] at hL
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem exists_ne_one_moves_self_of_stable_atEveryPrime (hZ : Zen_Cut_atEveryPrime p) (hE : T.E = ⊤) [FiniteDimensional R T.KK] (hst : ∀ d, ∀ z ∈ R, lnAAtEveryPrime T hE d z ∈ R)
    (O : Place (Qb p) T.KK) {d : X.F} (hd : d ≠ 1) (h : ∀ z ∈ R, z ∈ O.1 ↔ lnAAtEveryPrime T hE d z ∈ O.1) :
    ∃ d', d' ≠ 1 ∧ T.MapsPlaceTo₃ d' O O := by
  obtain ⟨m, m0, hm⟩ := exists_pow_stabilises_valuationSubring R (lnAAtEveryPrime T hE) O.1 d (hst d) h
  exact ⟨d ^ m, fun k => hd (eq_one_of_pow_eq_one_torsionFree_atEveryPrime hZ m0 k), (moves_place_iff_lineAction_atEveryPrime T hE _ _ _).2 hm⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
