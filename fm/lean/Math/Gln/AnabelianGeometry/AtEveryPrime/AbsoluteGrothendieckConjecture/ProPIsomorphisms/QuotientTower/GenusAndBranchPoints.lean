import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.GenusAndBranchPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.Stabilisers

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂ AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem act_eq_left_action_of_right_eq_one_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (e : T.E) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) (z : T.KK) :
    T.act e z = lnAAtEveryPrime T hE (e : ArithSemidirectProduct₂AtEveryPrime A).left z := by
  have : e = ⟨SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left, mem_geometricSubgroup_of_eq_top_atEveryPrime T hE _⟩ := Subtype.ext (SemidirectProduct.ext rfl he)
  exact congrArg (fun u => T.act u z) this

def fullActionTowerAtEveryPrime (T : Pre0AtEveryPrime A) (hF : IsFullTowerAtEveryPrime T) : PreAtEveryPrime A where
  toPre0AtEveryPrime := T
  ram := by
    classical
    obtain ⟨Oc, -, h2⟩ := exists_cusp_places_atEveryPrime T hF
    refine ⟨Finset.univ.image Oc, fun O e he he1 hO => ?_⟩
    obtain ⟨c, t, k⟩ := h2 O (e : ArithSemidirectProduct₂AtEveryPrime A).left (fun k => he1 (Subtype.ext (SemidirectProduct.ext k he)))
      ((moves_place_iff_lineAction_atEveryPrime T hF.1 _ _ _).2 fun z => by rw [← act_eq_left_action_of_right_eq_one_atEveryPrime T hF.1 e he]; exact hO z)
    exact ⟨Oc c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ⟨SemidirectProduct.inl t, mem_geometricSubgroup_of_eq_top_atEveryPrime T hF.1 t⟩, rfl,
      (moves_place_iff_lineAction_atEveryPrime T hF.1 _ _ _).1 k⟩
  cusp := fun O => by
    have k : ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → T.MapsPlaceTo₃ (e : ArithSemidirectProduct₂AtEveryPrime A).left O O :=
      fun e he hO => (moves_place_iff_lineAction_atEveryPrime T hF.1 _ _ _).2 fun z => by rw [← act_eq_left_action_of_right_eq_one_atEveryPrime T hF.1 e he]; exact hO z
    rcases hF.2.2 O with q | ⟨c, t, q⟩
    · exact ⟨⟨0, X.hyp.2.1.1⟩, 1, fun e he hO => by rw [q _ (k e he hO)]; exact one_mem _⟩
    · exact ⟨c, t, fun e he hO => (q _).1 (k e he hO)⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem genus_quotient_le_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hR : RiemannHurwitzWithPoints) (T : Pre0AtEveryPrime A) (hF : IsFullTowerAtEveryPrime T)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (j : M →+* T.KK)
    (hj : ∀ c, j (algebraMap (Qb p) M c) = algebraMap (Qb p) T.KK c) (hr : ∀ z, z ∈ T.M V ↔ ∃ m, j m = z)
    (S : Finset (Place (Qb p) M)) (hS : ∀ (O : Place (Qb p) T.KK) (W : Place (Qb p) M), O.1.comap j = W.1 → W ∉ S →
      ∀ d ∈ V, T.MapsPlaceTo₃ d O O → d = 1)
    (hg : 2 * (gen (Qb p) M : ℤ) - 2 + S.card ≤ V.index * (2 * (X.g : ℤ) - 2 + X.n)) :
    gen (Qb p) (T.M ⊤) ≤ X.g := by
  classical
  have hE := hF.1
  have hDt : T.D = ⊤ := eq_top_iff.mpr fun d _ => mem_geometricSubgroup_of_eq_top_atEveryPrime T hE d
  have := (h.w.w.gal X A T V hV).1
  have := finiteDimensional_fixedField_top_atEveryPrime T V
  have hdeg : Module.finrank (T.M ⊤) (T.M V) = V.index := by
    have h1 := (h.w.w.gal X A T ⊤ isOpen_univ).2.2.2.1 V hV le_top
    rw [hDt, top_inf_eq, top_inf_eq, Subgroup.relIndex_top_right,
      ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M ⊤) (T.M V)] at h1
    have hpos : 0 < Module.finrank (RatFunc (Qb p)) (T.M ⊤) := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (mul_comm _ _))
  let e : M ≃+* T.M V := RingEquiv.ofBijective (j.codRestrict (T.M V) fun m => (hr _).2 ⟨m, rfl⟩)
    ⟨RingHom.injective _, fun z => by
      obtain ⟨m, hm⟩ := (hr z).1 z.2
      exact ⟨m, Subtype.ext hm⟩⟩
  let _ : Algebra (T.M ⊤) M := (e.symm.toRingHom.comp (algebraMap (T.M ⊤) (T.M V))).toAlgebra
  let e' : M ≃ₐ[T.M ⊤] T.M V := AlgEquiv.ofRingEquiv (f := e) fun z => e.apply_symm_apply _
  have hm : ∀ z : T.M ⊤, j (algebraMap (T.M ⊤) M z) = z := fun z => congrArg Subtype.val (e'.commutes z)
  have : FiniteDimensional (T.M ⊤) M := e'.symm.toLinearEquiv.finiteDimensional
  have : IsScalarTower (Qb p) (T.M ⊤) M := IsScalarTower.of_algebraMap_eq fun c => j.injective (by rw [hj, hm]; rfl)
  obtain ⟨Oc, hOc, -⟩ := exists_cusp_places_atEveryPrime T hF
  have hb : ∀ (O : Place (Qb p) T.KK) c, (∀ z : T.M ⊤, (z : T.KK) ∈ (Oc c).1 ↔ (z : T.KK) ∈ O.1) →
      ∃ d, ∀ g, T.MapsPlaceTo₃ g O O ↔ g ∈ Cyc (d * X.x c * d⁻¹) := fun O c k => by
    obtain ⟨d, -, hd⟩ := (places_agree_on_fixedField_iff_exists_mv_atEveryPrime T ⊤ isOpen_univ (Oc c) O).1 fun z hz => k ⟨z, hz⟩
    exact ⟨d, fun g => by rw [mv_self_iff_mv_conj_self_atEveryPrime T hE hd, hOc, mem_cyc_conj_iff₃]⟩
  have hinj : Function.Injective fun c => fixedFieldPlaceAtEveryPrime T ⊤ (Oc c) := fun c c' hcc => by
    obtain ⟨d, hd⟩ := hb (Oc c') c fun z => SetLike.ext_iff.1 (congrArg Subtype.val hcc) z
    exact ((h.w.w.cuspCondition₂ X A ⊤ isOpen_univ).1 c c' d 1 (X.x c') ((hZ X).1 c') ((hd _).1 ((hOc _ _).2 (self_mem_cyc₅ _)))
      (by simpa using self_mem_cyc₅ (X.x c'))).1
  have g2 := hR (Qb p) (T.M ⊤) M (Finset.univ.image fun c => fixedFieldPlaceAtEveryPrime T ⊤ (Oc c)) S fun W U hU hW => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨O1, h1⟩ := exists_valuationSubring_comap_eq₁₇ j W.1
    have h0 : ∀ m, j m ∈ O1 ↔ m ∈ W.1 := fun m => SetLike.ext_iff.1 h1 m
    let O : Place (Qb p) T.KK := ⟨O1, fun c => hj c ▸ (h0 _).2 (W.2.1 c),
      fun ht => W.2.2 (eq_top_iff.mpr fun r _ => (h0 r).mp (ht ▸ ValuationSubring.mem_top _))⟩
    obtain ⟨d, hd⟩ := hb O c fun z => ((SetLike.ext_iff.1 hW z).symm.trans (h0 _).symm).trans (by rw [hm])
    obtain ⟨g, g1, g2, g3⟩ := exists_ne_one_mem_open_inf_cyc_atEveryPrime hZ hV hN c d
    by_contra k
    exact g3 (hS O W h1 k g g1 ((hd g).2 g2))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, e'.toLinearEquiv.finrank_eq,
    hdeg] at g2
  have g3 := le_of_mul_le_mul_left (g2.trans hg) (by exact_mod_cast index_pos_of_isOpen_atEveryPrime hV)
  omega

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
