import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.CuspPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
open scoped IntermediateField

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_cusp_places_atEveryPrime (T : Pre0AtEveryPrime A) (hF : IsFullTowerAtEveryPrime T) : ∃ Oc : Fin X.n → Place (Qb p) T.KK,
    (∀ c d, T.MapsPlaceTo₃ d (Oc c) (Oc c) ↔ d ∈ Cyc (X.x c)) ∧
    ∀ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 → T.MapsPlaceTo₃ d O O → ∃ c t, T.MapsPlaceTo₃ t (Oc c) O := by
  have hE := hF.1
  have h0 : ∀ c : Fin X.n, ∃ O : Place (Qb p) T.KK, ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c) := fun c => by
    simpa using (hF.2.1 c 1).exists
  choose Oc hOc using h0
  refine ⟨Oc, hOc, fun O d hd hm => ?_⟩
  obtain ⟨c, t, h⟩ := (hF.2.2 O).resolve_left fun h => hd (h d hm)
  have hP : ∀ d, T.MapsPlaceTo₃ d (lnPAtEveryPrime T hE t (Oc c)) (lnPAtEveryPrime T hE t (Oc c)) ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
    intro d
    rw [stabilizes_translatedPlace_iff_atEveryPrime, hOc, CoordinateOnTheLine.mem_cyc_conj_iff₃]
  refine ⟨c, t, ?_⟩
  rw [(hF.2.1 c t).unique h hP, moves_place_iff_lineAction_atEveryPrime T hE]
  intro z
  rw [mem_translatedPlace_atEveryPrime, line_action_inv_apply_apply_atEveryPrime]

theorem eq_one_of_pow_eq_one_torsionFree_atEveryPrime (hZ : Zen_Cut_atEveryPrime p) {d : X.F} {m : ℕ} (hm : 0 < m) (h : d ^ m = 1) : d = 1 := by
  have h1 : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h⟩
  have h2 := (hZ X).2.2.1 (Subgroup.zpowers d) h1.finite_zpowers
  exact Subgroup.zpowers_eq_bot.1 h2

theorem mem_subfield_of_faithful_action_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (L : Subfield T.KK) (h1 : ∀ z ∈ T.M ⊤, z ∈ L)
    (h2 : ∀ d : X.F, (∀ z ∈ L, lnAAtEveryPrime T hE d z = z) → d = 1) (z : T.KK) : z ∈ L := by
  have : IsGalois (T.M ⊤) T.KK := isGalois_fixedField_tower_atEveryPrime T ⊤
  let L' : IntermediateField (T.M ⊤) T.KK := L.toIntermediateField fun r => h1 r r.2
  have h3 : L'.fixingSubgroup = ⊥ := eq_bot_iff.2 fun γ hγ => by
    obtain ⟨d, ⟨-, hd⟩, -⟩ := existsUnique_algEquiv_eq_towerAction₂_atEveryPrime T ⊤ isOpen_univ γ
    have h4 := h2 d fun z hz => by
      rw [← action_eq_lineAction_atEveryPrime, ← hd]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ z hz
    refine Subgroup.mem_bot.2 (AlgEquiv.ext fun z => ?_)
    rw [hd, h4, towerAction_one₃_atEveryPrime]; rfl
  have h5 := InfiniteGalois.fixedField_fixingSubgroup L'
  rw [h3, IntermediateField.fixedField_bot] at h5
  have h6 : z ∈ L' := h5 ▸ IntermediateField.mem_top
  exact h6

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
