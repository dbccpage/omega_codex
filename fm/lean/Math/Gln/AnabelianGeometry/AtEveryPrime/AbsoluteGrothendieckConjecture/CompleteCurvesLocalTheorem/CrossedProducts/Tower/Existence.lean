import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.FiniteSpanOfInvariants


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl

theorem to_Tow_atEveryPrime (hI : InAtEveryPrime p) (hfam : ApproximantFamilyExistsAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) : TowerPropertyAtEveryPrime p := by
  intro X A hG Φ a y hy hfree
  let KK : IntermediateField (Qb p) (Φ.C 0) := IntermediateField.adjoin _ {u | ∃ l j, u = y l j}
  let f : ∀ l, Φ.J l → KK := fun l j => ⟨y l j, IntermediateField.subset_adjoin _ _ ⟨l, j, rfl⟩⟩
  let τ : KK →+* Φ.C 0 := KK.val.toRingHom
  have hτ : Φ.IsEmbeddingOverAlgClosure τ := fun _ => rfl
  have hf : IntermediateField.adjoin (Qb p) {u : KK | ∃ l j, u = f l j} = ⊤ := by
    apply IntermediateField.lift_injective KK
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    exact Set.ext fun u => ⟨fun ⟨_, ⟨l, j, h⟩, h'⟩ => ⟨l, j, h' ▸ h ▸ rfl⟩, fun ⟨l, j, h⟩ => ⟨f l j, ⟨l, j, rfl⟩, h.symm⟩⟩
  obtain ⟨j0, hj0⟩ := ((hyy X A hG Φ a 0).2 _ (hy 0).1).2.2.2.1
  have hj0 : y 0 j0 ∉ (Φ.z 0).G.C' := hj0
  have htr : Transcendental (Qb p) (y 0 j0) := fun h => hj0 (by
    obtain ⟨s, hs⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact ((Φ.z 0).G.memIffMemRangeEmbedding _).2 ⟨_, hs⟩)
  have htr' : Transcendental (Qb p) (f 0 j0) := fun h => htr (h.algHom KK.val)
  let ev : RatFunc (Qb p) →ₐ[Qb p] KK := RatFunc.liftAlgHom (Polynomial.aeval (f 0 j0))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.1 htr'))
  letI : Algebra (RatFunc (Qb p)) KK := ev.toRingHom.toAlgebra
  haveI : IsScalarTower (Qb p) (RatFunc (Qb p)) KK := IsScalarTower.of_algebraMap_eq fun s => (ev.commutes s).symm
  have hev : ∀ q : Polynomial (Qb p), ev (algebraMap _ _ q) = Polynomial.aeval (f 0 j0) q := fun q => by
    have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (f 0 j0))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.1 htr')) q 1
    simpa using this
  have hx : algebraMap (RatFunc (Qb p)) KK RatFunc.X = f 0 j0 := by
    rw [← RatFunc.algebraMap_X]
    exact (hev _).trans (Polynomial.aeval_X _)
  have hι : ∀ m j, y m (Φ.ι0 m j) = y 0 j := fun m j => by
    induction m with
    | zero => rfl
    | succ m ih => exact ((hy m).2 _).trans ih
  haveI : Algebra.IsAlgebraic (RatFunc (Qb p)) KK := ⟨fun z => IsIntegral.isAlgebraic (to_ind_atEveryPrime Φ f hf
    (IsIntegral (RatFunc (Qb p))) (fun s => by
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) KK]
      exact isIntegral_algebraMap) (fun l j => ?_) (fun _ _ => IsIntegral.add) (fun _ _ => IsIntegral.mul)
    (fun _ => IsIntegral.inv) z)⟩
  swap
  · have hm : ∀ j, y l j ∈ RatioFieldOverAlgClosure p (y l) := fun j => IntermediateField.subset_adjoin _ _
      ⟨j, Φ.ι0 l a, by rw [(hy l).1.1, div_one]⟩
    have h1 := to_alg _ ((hyy X A hG Φ a l).2 _ (hy l).1).2.1 (hι l j0 ▸ hm (Φ.ι0 l j0)) (hm j) htr
    let e := Polynomial.algEquivOfTranscendental (Qb p) (y 0 j0) htr
    letI : Algebra (Polynomial (Qb p)) KK := (Polynomial.aeval (R := Qb p) (f 0 j0)).toRingHom.toAlgebra
    haveI : IsScalarTower (Polynomial (Qb p)) (RatFunc (Qb p)) KK :=
      IsScalarTower.of_algebraMap_eq fun q => (hev q).symm
    have h2 : IsAlgebraic (Polynomial (Qb p)) (f l j) :=
      IsAlgebraic.of_ringHom_of_comp_eq e τ h1 e.surjective τ.injective (RingHom.ext fun q => by
        refine Eq.trans ?_ (Polynomial.aeval_algHom_apply KK.val (f 0 j0) q)
        change (Algebra.adjoin (Qb p) {y 0 j0}).val (e q) = _
        rw [Polynomial.algEquivOfTranscendental_apply, ← Polynomial.aeval_algHom_apply]
        rfl)
    exact (h2.extendScalars (IsFractionRing.injective _ _)).isIntegral
  let T : Pre0AtEveryPrime A :=
    { KK := KK
      E := to_E_atEveryPrime Φ f
      act := to_act_atEveryPrime Φ f hf
      faith := (injective_iff_map_eq_one _).2 fun e he => by
        have r := to_act_rel_atEveryPrime Φ f hf e
        rw [he] at r
        have h1 : (e : CrossedProductAtEveryPrime A).right = 1 :=
          Subtype.ext (AlgEquiv.ext fun s => ((algebraMap (Qb p) KK).injective (r.1 s)).symm)
        have h2 : (e : CrossedProductAtEveryPrime A) = AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (e : CrossedProductAtEveryPrime A).left := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.ext rfl h1
        have h3 := hfree _ ((Φ.mem0 _).1 e.2.1).1 fun l => by
          have := levelAction_embedding_act_eq_atEveryPrime Φ f hf τ hτ e l
          rw [he, h2] at this
          exact this
        exact Subtype.ext (h2.trans (by rw [h3, map_one]; rfl))
      semi := fun e s => (to_act_rel_atEveryPrime Φ f hf e).1 s
      cont := fun z => by
        obtain ⟨l, U, h1, h2⟩ := to_cont_atEveryPrime Φ f hf z
        exact ⟨Φ.V l, U, (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1, h1, fun e a b => h2 e a b⟩
      img := fun N hN => by
        obtain ⟨l, hl⟩ := (hfam X A).2 Φ N hN
        obtain ⟨U, h1, h2⟩ := to_img_atEveryPrime Φ f hf hI hyy hcnt hG τ hτ hy l
        exact ⟨U, h1, fun σ hσ => let ⟨e, a, b⟩ := h2 σ hσ; ⟨e, hl a, b⟩⟩
      D_closed := (to_closed_atEveryPrime Φ f hf).preimage (f := fun v : X.F => (v, (1 : A.G1))) (by fun_prop)
      fixX := act_ratFunc_eq_of_right_eq_one_atEveryPrime Φ f hf hx
      fin := to_fin_atEveryPrime Φ f hf hx hyy hcnt hG τ hτ hy }
  refine ⟨T, f, τ, ⟨hf, fun e he => he.1, fun l j => Subtype.ext ((hy l).2 j), ⟨j0, hx⟩, levelAction_embedding_act_eq_atEveryPrime Φ f hf,
    fun v hv t g ht hg h => ?_⟩, ⟨hτ, ?_, hy⟩, fun _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := to_max_atEveryPrime Φ f hf hv t g ht hg h
    exact ⟨h1, fun u => (h2 u).trans (congrArg t (by
      simp only [Pre0AtEveryPrime.a, dif_pos (show AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v ∈ T.E from h1)]
      rfl))⟩
  · change τ (algebraMap (RatFunc (Qb p)) KK RatFunc.X) ∉ _
    rw [hx]
    exact hj0

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To

end
