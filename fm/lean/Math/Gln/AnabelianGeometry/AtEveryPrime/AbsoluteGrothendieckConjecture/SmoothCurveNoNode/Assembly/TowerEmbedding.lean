import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.TowerEmbedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part03
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerUniqueness.Uniqueness

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductTowers.E3

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_place_fixed_by_other_cusp_group_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (c0 : Fin X.n) (T : Pre0AtEveryPrime A) (hL : LegAtEveryPrime T) (hN : NodeAtEveryPrime T) :
    ∃ (O : Place (Qb p) T.KK) (c : Fin X.n) (t d : X.F), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O ∧ d ∈ Cyc (t * X.x c * t⁻¹) ∧
      Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) := by
  obtain ⟨O, c, t, d, hd, hm, hI⟩ := hL
  by_cases hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)
  · exact ⟨O, c, t, d, hd, hm, hI, hne⟩
  rw [not_not.mp hne] at hI
  obtain ⟨O2, f, hf, hfc⟩ := hN
  have hf0 : f ∉ Cyc (X.x c0) := fun k => hfc ⟨c0, 1, by simpa using k⟩
  obtain ⟨O3, h3⟩ := exists_movesPlace_to_atEveryPrime T (T.D.inv_mem hf.1) O
  have h4 := movesPlace_mul₂_atEveryPrime _ (movesPlace_mul₂_atEveryPrime _ h3 hm) (movesPlace_inv₂_atEveryPrime _ h3)
  rw [inv_inv, ← mul_assoc] at h4
  exact ⟨O3, c0, f, _, conj_ne_one_of_ne_one_atEveryPrime hd, h4, conj_mem_cyc_conj_of_mem₄ _ hI, cyc_conj_ne_of_notMem_atEveryPrime h hf0⟩

theorem exists_open_subgroup_le_towers_agree_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (h2 : Two_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (c0 : Fin X.n) (T : PreAtEveryPrime A) (T' : FinitelyRamifiedTowerAtEveryPrime A)
    (hn : 2 ≤ X.n) (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hF : T.Full) (hL : LegAtEveryPrime T'.toPre0AtEveryPrime) (hN : NodeAtEveryPrime T'.toPre0AtEveryPrime)
    (N : Subgroup X.F) (hNo : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime W := by
  obtain ⟨O', c, t, d, hd, hm, hI, hne⟩ := exists_place_fixed_by_other_cusp_group_atEveryPrime h c0 T'.toPre0AtEveryPrime hL hN
  obtain ⟨O, hO, -⟩ := hF.2.2.1 c t
  obtain ⟨V0, h0, h1⟩ := S8.exists_two_independent_forms_small_levels_atEveryPrime h.gal h.om T hF.2.1
  obtain ⟨V0', h0', h1'⟩ := h2 (R.om1AtEveryPrime p) X A T' hL hN
  have hN' : IsOpen ((N ⊓ (V0 ⊓ V0') : Subgroup X.F) : Set X.F) := hNo.inter (h0.inter h0')
  obtain ⟨M, n, G, E, hf, hle, hk⟩ := R.key1AtEveryPrime p h X A c0 c t _ hn hat hne hN'
  obtain ⟨io, q, f1, -⟩ := hk (toFinitelyRamifiedTowerAtEveryPrime T) (h1 _ hN' (inf_le_right.trans inf_le_left)) O 1 d M.V.one_mem hd
    ((hO d).2 hI) (by simpa using hI)
  obtain ⟨io', q', f1', -⟩ := hk T' (h1' _ hN' (inf_le_right.trans inf_le_right)) O' 1 d M.V.one_mem hd hm
    (by simpa using hI)
  obtain ⟨i, g1, g2⟩ := (f1.and f1').exists
  obtain ⟨α, β, hα, hαβ⟩ := R.exists_factor_pair_of_same_class_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) (finiteSetInFiniteExtension_holds_atEveryPrime p h) M hf G (toFinitelyRamifiedTowerAtEveryPrime T) T' _ _ _ _ g1.1 g2.1
    (g1.2.trans g2.2.symm)
  refine ⟨M.V, M.ex.1, hle.trans inf_le_left,
    S8.same_curve_of_proportional_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime _ G _ _ g1.1.1 g2.1.1 α β hα (fun hβ => ?_) hαβ⟩
  obtain ⟨g, ⟨w, hw, hg⟩, g', -, hi⟩ := h1 M.V M.ex.1 (hle.trans (inf_le_right.trans inf_le_left))
  obtain ⟨g'', hg''⟩ := R.exists_tower_form_atEveryPrime h.gal (R.om1AtEveryPrime p) T' M.ex.1 hw
  have h2 := hαβ w g g'' hw hg hg''
  rw [hβ, mul_zero] at h2
  exact hi.ne_zero 0 ((map_eq_zero _).mp ((mul_eq_zero.mp h2).resolve_right hα))

theorem full_tower_embeds_tower_with_node_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (h2 : Two_Cut_atEveryPrime p) : Emb_Cut_atEveryPrime p := by
  intro X A c0 T T' hn hat hF hL hN
  obtain ⟨θ, hs, hr⟩ : ∃ θ : T.KK →+* T'.KK,
      (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ u' ∈ WeightOneHomomorphismsAtEveryPrime A V,
        θ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = formRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u' :=
    R.e3_theta_atEveryPrime h.gal (R.om1AtEveryPrime p) (toFinitelyRamifiedTowerAtEveryPrime T) T' hF.2.1 (exists_open_subgroup_le_towers_agree_atEveryPrime h h2 c0 T T' hn hat hF hL hN)
  refine ⟨{ θ with commutes' := hs }, fun d hd z => ?_⟩
  have m : (SemidirectProduct.inl d : ArithSemidirectProduct₂AtEveryPrime A) ∈ T.E := hF.1 ▸ Subgroup.mem_top _
  let e : T.E := ⟨_, m⟩
  let e' : T'.E := ⟨_, hd⟩
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField
    (RingHom.eqLocusField (θ.comp (T.act e : T.KK →+* T.KK)) ((T'.act e' : T'.KK →+* T'.KK).comp θ)) fun s => by
      show θ (T.act e _) = T'.act e' (θ _)
      rw [T.semi, hs, hs, T'.semi]
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hV := i.2.1
    have hw := i.2.2.1
    have hw' := i.2.2.2.1
    obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw
    obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw'
    show θ (T.act e (formRatio₂AtEveryPrime T.toPre0AtEveryPrime i.1.1 i.1.2.1 i.1.2.2)) = T'.act e' (θ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime i.1.1 i.1.2.1 i.1.2.2))
    rw [hr _ hV _ hw _ hw', R.act_form_ratio_atEveryPrime h.gal (R.om1AtEveryPrime p) (R.conjugationStatement_holds_atEveryPrime p) T' e' hV hw hw',
      ProPCurveIsomorphisms.TowerUniqueness.act_form_ratio₂_atEveryPrime h.gal h.om h.conj T e hV hw hw', hr _ hV' _ a1 _ a2]
  rw [e3_top_atEveryPrime h.gal h.om T hF.2.1] at hS
  have k : θ (T.act e z) = T'.act e' (θ z) := hS (IntermediateField.mem_top (x := z))
  show θ (T.a d z) = T'.a d (θ z)
  rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime m, geometricAction_eq_act_inl_atEveryPrime T'.toPre0AtEveryPrime hd]
  exact k

end

end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
