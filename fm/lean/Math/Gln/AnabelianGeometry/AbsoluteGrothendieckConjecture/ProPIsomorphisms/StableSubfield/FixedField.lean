import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.CuspPlaces

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem exists_action_on_stable_intermediateField {k K F : Type} [Field k] [Field K] [Algebra k K] [Group F] (R : IntermediateField k K)
    (ac : F →* RingAut K) (h : ∀ d, ∀ z ∈ R, ac d z ∈ R) :
    ∃ a : F →* RingAut R, ∀ d (z : R), (a d z : K) = ac d z := by
  have hinv : ∀ d z, ac d⁻¹ (ac d z) = z := fun d z => by
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  exact ⟨MonoidHom.mk' (fun d =>
    { toFun := fun r => ⟨_, h d r r.2⟩
      invFun := fun r => ⟨_, h d⁻¹ r r.2⟩
      left_inv := fun r => Subtype.ext (hinv d r)
      right_inv := fun r => Subtype.ext (by simpa using hinv d⁻¹ r)
      map_mul' := fun r r' => Subtype.ext (map_mul (ac d) (r : K) r')
      map_add' := fun r r' => Subtype.ext (map_add (ac d) (r : K) r') }) fun d d' =>
    RingEquiv.ext fun r => Subtype.ext (by
      change ac (d * d') r = ac d (ac d' r)
      rw [map_mul]; rfl), fun _ _ => rfl⟩

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (R : IntermediateField (Qb p) T.KK)

def stableSubfieldFixed : IntermediateField (Qb p) (T.M ⊤) := R.comap ((T.M ⊤).val.restrictScalars (Qb p))

def stableSubfieldFixedInclusion : stableSubfieldFixed T R →+* R :=
  ((algebraMap (T.M ⊤) T.KK).comp (algebraMap (stableSubfieldFixed T R) (T.M ⊤))).codRestrict R fun z => z.2

theorem exists_transcendental_mem_stableSubfieldFixed (hE : T.E = ⊤) (hst : ∀ d, ∀ z ∈ R, lnA T hE d z ∈ R)
    (hne : ∃ d, ¬ ∀ z ∈ R, lnA T hE d z = z) : ∃ y : T.M ⊤, Transcendental (Qb p) y ∧ y ∈ stableSubfieldFixed T R := by
  obtain ⟨a, ha⟩ := exists_action_on_stable_intermediateField R (lnA T hE) hst
  obtain ⟨d, hd⟩ := hne
  obtain ⟨x, hx⟩ : ∃ x : R, Transcendental (Qb p) x := by
    by_contra hc
    refine hd fun z hz => ?_
    have h1 : IsAlgebraic (Qb p) (⟨z, hz⟩ : R) := not_not.1 fun k => hc ⟨_, k⟩
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) _
      (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible h1.isIntegral))
    rw [show z = algebraMap (Qb p) T.KK c from (congrArg Subtype.val hc).symm, lineAction_algebraMap]
  obtain ⟨N, n1, n2⟩ := exists_isOpen_lineAction_fixed T hE x
  obtain ⟨y, y1, y2⟩ := E3.e3_fixed_tr a x hx (finite_orbit_of_open_subgroup_fixes a x N n1 fun d hd => Subtype.ext ((ha _ _).trans (n2 d hd)))
  refine ⟨⟨y, (mem_fixedField_iff_lineAction T hE ⊤ _).2 fun d _ => (ha _ _).symm.trans (congrArg Subtype.val (y2 d))⟩, fun k => y1 ?_, y.2⟩
  exact (isAlgebraic_algHom_iff R.val Subtype.val_injective).1 (k.algHom ((T.M ⊤).val.restrictScalars (Qb p)))

theorem finiteDimensional_of_faithful_stableSubfield (hE : T.E = ⊤) (hfa : ∀ d, (∀ z ∈ R, lnA T hE d z = z) → d = 1)
    [FiniteDimensional (stableSubfieldFixed T R) (T.M ⊤)] : FiniteDimensional R T.KK := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := stableSubfieldFixed T R) (M := T.M ⊤)
  let L := IntermediateField.adjoin R (Set.range fun i => (s i : T.KK))
  have hL : FiniteDimensional R L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact IsIntegral.map_of_comp_eq (stableSubfieldFixedInclusion T R) (algebraMap (T.M ⊤) T.KK) rfl (Algebra.IsIntegral.isIntegral (s i)))
  have hR : ∀ z ∈ R, z ∈ L := fun z hz => L.algebraMap_mem ⟨z, hz⟩
  have key : ∀ u ∈ Submodule.span (stableSubfieldFixed T R) (Set.range s), (u : T.KK) ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | zero => exact L.zero_mem
    | add a b _ _ k1 k2 => exact L.add_mem k1 k2
    | smul r a _ k => exact L.mul_mem (hR _ r.2) k
  have ht : L = ⊤ := eq_top_iff.2 fun z _ => mem_subfield_of_faithful_action T hE L.toSubfield
    (fun z hz => key ⟨z, hz⟩ (hs ▸ Submodule.mem_top)) (fun d hd => hfa d fun z hz => hd z (hR z hz)) z
  rw [ht] at hL
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem exists_ne_one_moves_self_of_stable (hZ : Zen_Cut p) (hE : T.E = ⊤) [FiniteDimensional R T.KK] (hst : ∀ d, ∀ z ∈ R, lnA T hE d z ∈ R)
    (O : Place (Qb p) T.KK) {d : X.F} (hd : d ≠ 1) (h : ∀ z ∈ R, z ∈ O.1 ↔ lnA T hE d z ∈ O.1) :
    ∃ d', d' ≠ 1 ∧ T.MapsPlaceTo₃ d' O O := by
  obtain ⟨m, m0, hm⟩ := exists_pow_stabilises_valuationSubring R (lnA T hE) O.1 d (hst d) h
  exact ⟨d ^ m, fun k => hd (eq_one_of_pow_eq_one_torsionFree hZ m0 k), (moves_place_iff_lineAction T hE _ _ _).2 hm⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
