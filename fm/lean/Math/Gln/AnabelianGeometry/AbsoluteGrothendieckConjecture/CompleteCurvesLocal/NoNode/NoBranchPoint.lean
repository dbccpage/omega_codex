import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.UnramifiedTowerComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.FullTowerNoNode

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 Pre SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Om closedSurfaceTowers_Conj)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem n_emb (T : Pre A) (hT : T.Tower) (T' : FinitelyRamifiedPretower A) (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0 W) :
    ∃ θ : T.KK →ₐ[Qb p] T'.KK, ∀ d ∈ T.D, d ∈ T'.D → ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z) := by
  obtain ⟨θ, hs, hr⟩ : ∃ θ : T.KK →+* T'.KK,
      (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHoms A V, ∀ u' ∈ SurfaceWeightOneHoms A V,
        θ (characterFormRatio T.toPre0 V u u') = characterFormRatio T'.toPre0 V u u' :=
    R.e3_theta (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om1 p) (toFinitelyRamifiedPretower T) T' hT hgood
  have k0 : ∀ (e : T.E) {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ {w w' : X.F → ℂ_[p]}, w ∈ SurfaceWeightOneHoms A V →
      w' ∈ SurfaceWeightOneHoms A V → T.act e (characterFormRatio T.toPre0 V w w') =
        characterFormRatio T.toPre0 (conjKernelSubgroup (e : ArithSemidirectProduct A) V) (e3_tr (e : ArithSemidirectProduct A) w) (e3_tr (e : ArithSemidirectProduct A) w') :=
    fun e _ hV _ _ hw hw' => R.act_formRatio (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om1 p) (closedSurfaceTowers_Conj1 p) (toFinitelyRamifiedPretower T) e hV hw hw'
  refine ⟨{ θ with commutes' := hs }, fun d m hd z => ?_⟩
  let e : T.E := ⟨_, m⟩
  let e' : T'.E := ⟨_, hd⟩
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField
    (RingHom.eqLocusField (θ.comp (T.act e : T.KK →+* T.KK)) ((T'.act e' : T'.KK →+* T'.KK).comp θ)) fun s => by
      show θ (T.act e _) = T'.act e' (θ _)
      rw [T.semi, hs, hs, T'.semi]
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hV := i.2.1
    have hw := i.2.2.1
    have hw' := i.2.2.2.1
    obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem (closedSurfaceTowers_Conj p) T (e : ArithSemidirectProduct A) hV hw
    obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem (closedSurfaceTowers_Conj p) T (e : ArithSemidirectProduct A) hV hw'
    show θ (T.act e (characterFormRatio T.toPre0 i.1.1 i.1.2.1 i.1.2.2)) = T'.act e' (θ (characterFormRatio T.toPre0 i.1.1 i.1.2.1 i.1.2.2))
    rw [hr _ hV _ hw _ hw', R.act_formRatio (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om1 p) (closedSurfaceTowers_Conj1 p) T' e' hV hw hw',
      k0 e hV hw hw', hr _ hV' _ a1 _ a2]
  rw [e3_top (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) T hT] at hS
  have k : θ (T.act e z) = T'.act e' (θ z) := hS (IntermediateField.mem_top (x := z))
  show θ (T.a d z) = T'.a d (θ z)
  rw [deckAction_def_of_mem T.toPre0 m, deckAction_def_of_mem T'.toPre0 hd]
  exact k

theorem n_tr1 (T : Pre0 A) : Algebra.trdeg (Qb p) T.KK = 1 := by
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) T.KK := ⟨fun z => by
    obtain ⟨V, h1, h2⟩ := (closedSurfaceTowers_Gal p X A T ⊤ isOpen_univ).2.2.2.2.1 z
    have := (closedSurfaceTowers_Gal p X A T V h1).1
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨z, h2⟩ : T.M V))⟩
  exact AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc

theorem n_core (hF : FixedElementsStatement p) (hL : LevelStatement p) : CoreStatement₂ p := by
  rintro X A T' N hP ⟨T, h1, h2⟩ hN h3 ⟨O, d, hd1, hd⟩
  obtain ⟨θ, hθ⟩ := n_emb T h1 T' (n_same hF hL hP T h1 h2 T' hN h3)
  obtain ⟨k, hk, hkD⟩ := exists_pos_pow_mem_of_isOpen h2 d
  have hm := moves_pow₂ _ hd k
  let O1 : Place (Qb p) T.KK := ⟨O.1.comap θ.toRingHom, fun s => by
    show θ _ ∈ O.1
    rw [θ.commutes]
    exact O.2.1 s, fun e => O.2.2 (AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.valuationSubring_eq_top_of_trdeg_eq_one θ (n_tr1 T.toPre0) (n_tr1 T'.toPre0) O.1 fun z => by
      have : z ∈ O.1.comap θ.toRingHom := by
        rw [e]
        exact ValuationSubring.mem_top _
      exact this)⟩
  have h4 := T.cusp O1 ⟨_, hkD⟩ rfl fun z => by
    show θ z ∈ O.1 ↔ θ (T.act ⟨_, hkD⟩ z) ∈ O.1
    rw [← deckAction_def_of_mem T.toPre0 hkD, hθ _ hkD hm.1]
    exact hm.2 _
  exact hd1 (eq_one_of_pow_eq_one_surface (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) X hk
    (SemidirectProduct.inl_injective ((congrArg Subtype.val h4).trans (map_one _).symm)))

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N
