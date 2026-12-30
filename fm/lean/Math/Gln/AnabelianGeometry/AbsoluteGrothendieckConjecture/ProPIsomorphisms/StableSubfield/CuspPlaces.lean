import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.GaloisQuotientMap
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
open scoped IntermediateField
noncomputable section

theorem ringHom_finite_of_comp_finite_left {A B C : Type} [Field A] [Field B] [Field C] (f : A →+* B) (g : B →+* C)
    (h : (g.comp f).Finite) : f.Finite := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A C := h
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom A B C).toLinearMap g.injective

theorem exists_ratFunc_algHom_finite_of_transcendental {k M : Type} [Field k] [Field M] [Algebra k M] [Algebra (RatFunc k) M]
    [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M] (y : M) (hy : Transcendental k y) :
    ∃ φ : RatFunc k →ₐ[k] M, φ RatFunc.X = y ∧ (∀ r, φ r ∈ k⟮y⟯) ∧ φ.toRingHom.Finite := by
  have hfd : FiniteDimensional k⟮y⟯ M := FunctionField.finiteDimensional_of_adjoin_transcendental hy
  let e := RatFunc.algEquivOfTranscendental y hy
  refine ⟨k⟮y⟯.val.comp e.toAlgHom, RatFunc.algEquivOfTranscendental_X y hy, fun r => (e r).2, ?_⟩
  have h1 : (algebraMap k⟮y⟯ M).Finite := RingHom.finite_algebraMap.2 hfd
  exact h1.comp (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)

theorem finiteDimensional_subfield_of_transcendental_mem {k M : Type} [Field k] [Field M] [Algebra k M] [Algebra (RatFunc k) M]
    [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M] (M2 : IntermediateField k M) (y : M)
    (hy : Transcendental k y) (hm : y ∈ M2) : FiniteDimensional M2 M ∧ ∃ (_ : Algebra (RatFunc k) M2),
      IsScalarTower k (RatFunc k) M2 ∧ FiniteDimensional (RatFunc k) M2 := by
  obtain ⟨φ, -, h2, h3⟩ := exists_ratFunc_algHom_finite_of_transcendental y hy
  have hle : k⟮y⟯ ≤ M2 := IntermediateField.adjoin_simple_le_iff.2 hm
  let φ2 : RatFunc k →+* M2 := φ.toRingHom.codRestrict M2 fun r => hle (h2 r)
  have h4 : ((algebraMap M2 M).comp φ2).Finite := h3
  refine ⟨RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite h4), φ2.toAlgebra, ?_, ringHom_finite_of_comp_finite_left _ _ h4⟩
  letI := φ2.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (φ.commutes c).symm

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem exists_cusp_places (T : Pre0 A) (hF : IsFullTower T) : ∃ Oc : Fin X.n → Place (Qb p) T.KK,
    (∀ c d, T.MapsPlaceTo₃ d (Oc c) (Oc c) ↔ d ∈ Cyc (X.x c)) ∧
    ∀ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 → T.MapsPlaceTo₃ d O O → ∃ c t, T.MapsPlaceTo₃ t (Oc c) O := by
  have hE := hF.1
  have h0 : ∀ c : Fin X.n, ∃ O : Place (Qb p) T.KK, ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c) := fun c => by
    simpa using (hF.2.1 c 1).exists
  choose Oc hOc using h0
  refine ⟨Oc, hOc, fun O d hd hm => ?_⟩
  obtain ⟨c, t, h⟩ := (hF.2.2 O).resolve_left fun h => hd (h d hm)
  have hP : ∀ d, T.MapsPlaceTo₃ d (lnP T hE t (Oc c)) (lnP T hE t (Oc c)) ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
    intro d
    rw [stabilizes_translatedPlace_iff, hOc, CoordinateOnTheLine.mem_cyc_conj_iff₃]
  refine ⟨c, t, ?_⟩
  rw [(hF.2.1 c t).unique h hP, moves_place_iff_lineAction T hE]
  intro z
  rw [mem_translatedPlace, line_action_inv_apply_apply]

theorem eq_one_of_pow_eq_one_torsionFree (hZ : Zen_Cut p) {d : X.F} {m : ℕ} (hm : 0 < m) (h : d ^ m = 1) : d = 1 := by
  have h1 : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h⟩
  have h2 := (hZ X).2.2.1 (Subgroup.zpowers d) h1.finite_zpowers
  exact Subgroup.zpowers_eq_bot.1 h2

theorem mem_subfield_of_faithful_action (T : Pre0 A) (hE : T.E = ⊤) (L : Subfield T.KK) (h1 : ∀ z ∈ T.M ⊤, z ∈ L)
    (h2 : ∀ d : X.F, (∀ z ∈ L, lnA T hE d z = z) → d = 1) (z : T.KK) : z ∈ L := by
  have : IsGalois (T.M ⊤) T.KK := isGalois_fixedField_tower T ⊤
  let L' : IntermediateField (T.M ⊤) T.KK := L.toIntermediateField fun r => h1 r r.2
  have h3 : L'.fixingSubgroup = ⊥ := eq_bot_iff.2 fun γ hγ => by
    obtain ⟨d, ⟨-, hd⟩, -⟩ := existsUnique_algEquiv_eq_towerAction₂ T ⊤ isOpen_univ γ
    have h4 := h2 d fun z hz => by
      rw [← action_eq_lineAction, ← hd]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ z hz
    refine Subgroup.mem_bot.2 (AlgEquiv.ext fun z => ?_)
    rw [hd, h4, towerAction_one₃]; rfl
  have h5 := InfiniteGalois.fixedField_fixingSubgroup L'
  rw [h3, IntermediateField.fixedField_bot] at h5
  have h6 : z ∈ L' := h5 ▸ IntermediateField.mem_top
  exact h6

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
