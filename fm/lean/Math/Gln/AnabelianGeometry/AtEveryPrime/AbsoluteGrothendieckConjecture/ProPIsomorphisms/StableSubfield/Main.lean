import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.FixedField

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem stableSubfield_eq_top_of_faithful_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hR : RiemannHurwitzWithPoints) (T : Pre0AtEveryPrime A) (R : IntermediateField (Qb p) T.KK)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] (hF : IsFullTowerAtEveryPrime T) (hg : gen (Qb p) (T.M ⊤) ≤ X.g)
    (hst : ∀ d, ∀ z ∈ R, lnAAtEveryPrime T hF.1 d z ∈ R) (hfa : ∀ d, (∀ z ∈ R, lnAAtEveryPrime T hF.1 d z = z) → d = 1) : R = ⊤ := by
  classical
  have hE := hF.1
  let c0 : Fin X.n := ⟨0, X.hyp.2.1.1⟩
  have hx := (hZ X).1 c0
  obtain ⟨y, y1, y2⟩ := exists_transcendental_mem_stableSubfieldFixed_atEveryPrime T R hE hst ⟨X.x c0, fun k => hx (hfa _ k)⟩
  obtain ⟨f1, iR, iT, f2⟩ := finiteDimensional_subfield_of_transcendental_mem (stableSubfieldFixedAtEveryPrime T R) y y1 y2
  have f3 := finiteDimensional_of_faithful_stableSubfield_atEveryPrime T R hE hfa
  letI : Algebra (stableSubfieldFixedAtEveryPrime T R) R := (stableSubfieldFixedInclusionAtEveryPrime T R).toAlgebra
  obtain ⟨a, ha⟩ := exists_action_on_stable_intermediateField R (lnAAtEveryPrime T hE) hst
  have hi : Function.Injective a := (injective_iff_map_eq_one a).2 fun d hd => hfa d fun z hz =>
    (ha d ⟨z, hz⟩).symm.trans (by rw [hd]; rfl)
  have ho : ∀ z : R, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ N, a d z = z := fun z => by
    obtain ⟨N, n1, n2⟩ := exists_isOpen_lineAction_fixed_atEveryPrime T hE z
    exact ⟨N, n1, fun d hd => Subtype.ext ((ha _ _).trans (n2 d hd))⟩
  have hf : ∀ z : R, (∀ d, a d z = z) ↔ z ∈ Set.range (algebraMap (stableSubfieldFixedAtEveryPrime T R) R) := fun z =>
    ⟨fun k => ⟨⟨⟨z, (mem_fixedField_iff_lineAction_atEveryPrime T hE ⊤ _).2 fun d _ => (ha _ _).symm.trans (congrArg Subtype.val (k d))⟩, z.2⟩, rfl⟩, by
      rintro ⟨m, rfl⟩ d
      exact Subtype.ext ((ha _ _).trans ((mem_fixedField_iff_lineAction_atEveryPrime T hE ⊤ _).1 m.1.2 d trivial))⟩
  have : CharZero (stableSubfieldFixedAtEveryPrime T R) := charZero_of_injective_algebraMap (algebraMap (Qb p) (stableSubfieldFixedAtEveryPrime T R)).injective
  obtain ⟨hgal, φ, hφ, -, hφs⟩ := isGalois_and_exists_surjective_of_action a ho hf
  obtain ⟨ι, π, i1, i3, i4, i5⟩ := exists_galois_quotient_map a hi ho hf
  obtain ⟨Oc, hOc, hcu⟩ := exists_cusp_places_atEveryPrime T hF
  obtain ⟨bl0, -⟩ := fundamentalEquality_holds (Qb p) (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤)
  choose bl hbl using bl0
  let S' := Finset.univ.image fun c => fixedFieldPlaceAtEveryPrime T ⊤ (Oc c)
  let Q : Place (Qb p) (stableSubfieldFixedAtEveryPrime T R) → Prop := fun V => ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O ∧
    ∀ m : stableSubfieldFixedAtEveryPrime T R, ((m : T.M ⊤) : T.KK) ∈ O.1 ↔ m ∈ V.1
  let S2 := (S'.image bl).filter Q
  have hS' : ∀ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 → T.MapsPlaceTo₃ d O O → fixedFieldPlaceAtEveryPrime T ⊤ O ∈ S' := fun O d k1 k2 => by
    obtain ⟨c, t, k⟩ := hcu O d k1 k2
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, CoordinateOnTheLine.fixedFieldPlace_top_eq_of_mv_atEveryPrime T hE k⟩
  have hQ : ∀ V, Q V → V ∈ S2 := fun V hq => by
    obtain ⟨O, d, k1, k2, k3⟩ := id hq
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hS' O d k1 k2,
      Subtype.ext ((hbl _).symm.trans (ValuationSubring.ext _ _ k3))⟩, hq⟩
  have hover : ∀ W : Place (Qb p) (T.M ⊤), ∀ V ∈ S2, W.1.comap (algebraMap (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤)) = V.1 → W ∈ S' := by
    intro W V hV hW
    obtain ⟨O, d, k1, k2, k3⟩ := (Finset.mem_filter.1 hV).2
    obtain ⟨O', rfl⟩ := CoordinateOnTheLine.exists_fixedFieldPlace_top_eq_atEveryPrime T W
    obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := stableSubfieldFixedAtEveryPrime T R) (O.1.comap (algebraMap R T.KK)) (O'.1.comap (algebraMap R T.KK))
      fun m => (k3 m).trans (by rw [← hW]; rfl)
    obtain ⟨e, rfl⟩ := hφs δ
    have k4 : ∀ z ∈ R, z ∈ O.1 ↔ lnAAtEveryPrime T hE e z ∈ O'.1 := fun z hz => by
      rw [← ha e ⟨z, hz⟩, ← hφ]
      exact hδ ⟨z, hz⟩
    obtain ⟨d', k5, k6⟩ := exists_ne_one_moves_self_of_stable_atEveryPrime T R hZ hE hst O' (d := e * d * e⁻¹) (fun k => k1 (by simpa using k))
      fun z hz => by
        rw [lineAction_mul_atEveryPrime, lineAction_mul_atEveryPrime, ← k4 _ (hst _ _ (hst _ _ hz)), ← (moves_place_iff_lineAction_atEveryPrime T hE _ _ _).1 k2, k4 _ (hst _ _ hz), lineAction_apply_inv_atEveryPrime]
    exact hS' O' d' k5 k6
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hker : ∀ γ, FixesMaxProPUnramifiedOutside p S2 γ → π γ = 1 := by
    intro γ hγ
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := π γ)) (Ne.symm hne)
    refine hN (hγ (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage i3) ?_ ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ i4]
      exact hP _ N.isOpen inferInstance
    · intro V O' hV hO' δ hδ
      obtain ⟨O1, h1⟩ := exists_valuationSubring_comap_eq₁₇ (algebraMap R T.KK) (O'.comap ι)
      have h2 : ∀ z : R, (z : T.KK) ∈ O1 ↔ ι z ∈ O' := fun z => SetLike.ext_iff.1 h1 z
      have h0 : ∀ m : stableSubfieldFixedAtEveryPrime T R, ((m : T.M ⊤) : T.KK) ∈ O1 ↔ m ∈ V.1 := fun m => by
        rw [← hO', ValuationSubring.mem_comap, ← i1, ← h2]; rfl
      let O2 : Place (Qb p) T.KK := ⟨O1, fun c => (h0 (algebraMap (Qb p) _ c)).mpr (V.2.1 c),
        fun ht => V.2.2 (eq_top_iff.mpr fun r _ => (h0 r).mp (ht ▸ ValuationSubring.mem_top _))⟩
      have h3 : π δ = 1 := by
        by_contra k
        obtain ⟨d', k5, k6⟩ := exists_ne_one_moves_self_of_stable_atEveryPrime T R hZ hE hst O2 k fun z hz => by
          rw [← ha _ ⟨z, hz⟩]
          refine (h2 ⟨z, hz⟩).trans (Iff.trans ?_ (h2 _).symm)
          rw [← i5]
          exact hδ _
        exact hV (hQ V ⟨O2, d', k5, k6, h0⟩)
      show π δ ∈ N.toSubgroup
      rw [h3]
      exact one_mem _
  obtain ⟨m, hm, b, hb⟩ := W83.En.exists_freeSys_top_atEveryPrime X
  obtain ⟨g1, -⟩ := h.w.genG (stableSubfieldFixedAtEveryPrime T R) S2 m X.F b π ⟨_, hQ (bl (fixedFieldPlaceAtEveryPrime T ⊤ (Oc c0)))
    ⟨Oc c0, X.x c0, hx, (hOc _ _).2 (CoordinateOnTheLine.self_mem_cyc₅ _), fun m => by rw [← hbl]; rfl⟩⟩ hP hb i3 i4 hker
  have g2 := hR (Qb p) (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤) S2 S' hover
  have g3 : S'.card ≤ X.n := Finset.card_image_le.trans (by simp)
  have g4 : 3 ≤ 2 * X.g + X.n := X.hyp.2.1.2.1
  have g5 : Module.finrank (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤) = 1 := by
    have k0 : 0 < Module.finrank (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤) := Module.finrank_pos
    by_contra k
    have k1 : (2 : ℤ) ≤ Module.finrank (stableSubfieldFixedAtEveryPrime T R) (T.M ⊤) := by omega
    have k2 : (1 : ℤ) ≤ 2 * (gen (Qb p) (stableSubfieldFixedAtEveryPrime T R) : ℤ) - 2 + S2.card := by omega
    have k3 := mul_le_mul_of_nonneg_right k1 (zero_le_one.trans k2)
    omega
  rw [IntermediateField.finrank_eq_one_iff_eq_top] at g5
  exact eq_top_iff.2 fun z _ => mem_subfield_of_faithful_action_atEveryPrime T hE R.toSubfield
    (fun z hz => (g5.ge (IntermediateField.mem_top (x := (⟨z, hz⟩ : T.M ⊤))) :)) hfa z

theorem stable_faithful_subfield_eq_top_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hR : RiemannHurwitzWithPoints) : FaithfulStableSubfieldEqTopAtEveryPrime p := by
  intro X A T _ R hF hg h1 h2
  exact stableSubfield_eq_top_of_faithful_atEveryPrime h hZ hR T.toPre0AtEveryPrime R hF hg (fun d z hz => action_eq_lineAction_atEveryPrime T.toPre0AtEveryPrime hF.1 d z ▸ h1 d z hz)
    fun d hd => h2 d fun z hz => (action_eq_lineAction_atEveryPrime T.toPre0AtEveryPrime hF.1 d z).trans (hd z hz)

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
