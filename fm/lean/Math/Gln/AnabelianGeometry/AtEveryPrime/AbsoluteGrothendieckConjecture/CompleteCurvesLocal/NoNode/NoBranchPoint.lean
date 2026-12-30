import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.NoBranchPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.FormsPointsClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.UnramifiedTowerComparison

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime PreAtEveryPrime SurfaceWeightOneHomsAtEveryPrime GaloisTheoryStatementAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime)
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem n_emb_atEveryPrime (T : PreAtEveryPrime A) (hT : T.Tower) (T' : FinitelyRamifiedPretowerAtEveryPrime A) (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →ₐ[Qb p] T'.KK, ∀ d ∈ T.D, d ∈ T'.D → ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z) := by
  obtain ⟨θ, hs, hr⟩ : ∃ θ : T.KK →+* T'.KK,
      (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ u' ∈ SurfaceWeightOneHomsAtEveryPrime A V,
        θ (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatioAtEveryPrime T'.toPre0AtEveryPrime V u u' :=
    R.e3_theta_atEveryPrime (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Om1_atEveryPrime p) (toFinitelyRamifiedPretowerAtEveryPrime T) T' hT hgood
  have k0 : ∀ (e : T.E) {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ {w w' : X.F → ℂ_[p]}, w ∈ SurfaceWeightOneHomsAtEveryPrime A V →
      w' ∈ SurfaceWeightOneHomsAtEveryPrime A V → T.act e (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w') =
        characterFormRatioAtEveryPrime T.toPre0AtEveryPrime (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w') :=
    fun e _ hV _ _ hw hw' => R.act_formRatio_atEveryPrime (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Om1_atEveryPrime p) (closedSurfaceTowers_Conj1_atEveryPrime p) (toFinitelyRamifiedPretowerAtEveryPrime T) e hV hw hw'
  refine ⟨{ θ with commutes' := hs }, fun d m hd z => ?_⟩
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
    obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime (closedSurfaceTowers_Conj_atEveryPrime p) T (e : ArithSemidirectProductAtEveryPrime A) hV hw
    obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime (closedSurfaceTowers_Conj_atEveryPrime p) T (e : ArithSemidirectProductAtEveryPrime A) hV hw'
    show θ (T.act e (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime i.1.1 i.1.2.1 i.1.2.2)) = T'.act e' (θ (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime i.1.1 i.1.2.1 i.1.2.2))
    rw [hr _ hV _ hw _ hw', R.act_formRatio_atEveryPrime (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Om1_atEveryPrime p) (closedSurfaceTowers_Conj1_atEveryPrime p) T' e' hV hw hw',
      k0 e hV hw hw', hr _ hV' _ a1 _ a2]
  rw [e3_top_atEveryPrime (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Om_atEveryPrime p) T hT] at hS
  have k : θ (T.act e z) = T'.act e' (θ z) := hS (IntermediateField.mem_top (x := z))
  show θ (T.a d z) = T'.a d (θ z)
  rw [deckAction_def_of_mem_atEveryPrime T.toPre0AtEveryPrime m, deckAction_def_of_mem_atEveryPrime T'.toPre0AtEveryPrime hd]
  exact k

theorem n_tr1_atEveryPrime (T : Pre0AtEveryPrime A) : Algebra.trdeg (Qb p) T.KK = 1 := by
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) T.KK := ⟨fun z => by
    obtain ⟨V, h1, h2⟩ := (closedSurfaceTowers_Gal_atEveryPrime p X A T ⊤ isOpen_univ).2.2.2.2.1 z
    have := (closedSurfaceTowers_Gal_atEveryPrime p X A T V h1).1
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨z, h2⟩ : T.M V))⟩
  exact AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc

theorem n_core_atEveryPrime (hF : FixedElementsStatementAtEveryPrime p) (hL : LevelStatementAtEveryPrime p) : CoreStatement₂AtEveryPrime p := by
  rintro X A T' N hP ⟨T, h1, h2⟩ hN h3 ⟨O, d, hd1, hd⟩
  obtain ⟨θ, hθ⟩ := n_emb_atEveryPrime T h1 T' (n_same_atEveryPrime hF hL hP T h1 h2 T' hN h3)
  obtain ⟨k, hk, hkD⟩ := exists_pos_pow_mem_of_isOpen_atEveryPrime h2 d
  have hm := moves_pow₂_atEveryPrime _ hd k
  let O1 : Place (Qb p) T.KK := ⟨O.1.comap θ.toRingHom, fun s => by
    show θ _ ∈ O.1
    rw [θ.commutes]
    exact O.2.1 s, fun e => O.2.2 (AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.valuationSubring_eq_top_of_trdeg_eq_one θ (n_tr1_atEveryPrime T.toPre0AtEveryPrime) (n_tr1_atEveryPrime T'.toPre0AtEveryPrime) O.1 fun z => by
      have : z ∈ O.1.comap θ.toRingHom := by
        rw [e]
        exact ValuationSubring.mem_top _
      exact this)⟩
  have h4 := T.cusp O1 ⟨_, hkD⟩ rfl fun z => by
    show θ z ∈ O.1 ↔ θ (T.act ⟨_, hkD⟩ z) ∈ O.1
    rw [← deckAction_def_of_mem_atEveryPrime T.toPre0AtEveryPrime hkD, hθ _ hkD hm.1]
    exact hm.2 _
  exact hd1 (eq_one_of_pow_eq_one_surface_atEveryPrime (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) X hk
    (SemidirectProduct.inl_injective ((congrArg Subtype.val h4).trans (map_one _).symm)))

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
