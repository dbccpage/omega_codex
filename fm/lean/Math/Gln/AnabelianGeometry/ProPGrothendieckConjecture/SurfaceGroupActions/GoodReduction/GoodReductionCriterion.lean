import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise Classical
theorem gs_comap_of_fixed {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring k} {x : L} {R : ValuationSubring L} (τ : L ≃+* L) (σ : k → k)
    (h : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a)) (o : ∀ a, σ a ∈ O ↔ a ∈ O) (hx : τ x = x) (g : LiesOverGaussPoint O x R) : LiesOverGaussPoint O x (R.comap τ.toRingHom) := by
  have m : ∀ z, z ∈ R.comap τ.toRingHom ↔ τ z ∈ R := fun _ => Iff.rfl
  refine ⟨fun a => by rw [m, h, g.1, o], fun a ha => ?_⟩
  rw [valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, m, m, map_inv₀, ← map_eq_zero_iff τ τ.injective, ← valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, map_sub, hx, h]
  exact g.2 _ ((o a).2 ha)
theorem lf_of_compactSpace_of_isOpen_stabilizer {E L : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Field L] (Φ : E →* RingAut L)
    (h : ∀ z, IsOpen {e | Φ e z = z}) (e : E) : HasFiniteOrbits₂ (Φ e) := fun z => by
  let U : OpenSubgroup E := ⟨(MulAction.stabilizer (RingAut L) z).comap Φ, h z⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨n, n1, -, n2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup) Subgroup.index_ne_zero_of_finite e
  exact ⟨n, n1.ne', by rw [← map_pow]; exact n2⟩
theorem goodReductionCriterion_of_commutingBaseInertia : SenTheoryCharts.PlaceValuesAndConjugacy → NodalCurveReduction.DiscTreeStatement → SurfaceActionWeightCriterion.SmallDegreeCoordinate → SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ → CommutingBaseInertia → ReducesToFullTower → InertiaGeneratorExists → CurveFibresOfTowerAction := by
  rintro ev tre dg eo auxCountIdentity spc dkx p _ Y Z W T Φ ⟨h1, h2, h3, h4, h5, h6⟩ V hV
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := ((W.plc V).1.1 hV).1
  have rs : NodalCurveReduction.IsResidueMap₂ V (W.X.ev V) :=
    ⟨fun _ a _ b => place_ev_add v a b, fun _ a _ b => place_ev_mul v a b, fun _ a => ev_eq_zero_iff_valuation_lt_one v a, fun y => ⟨_, c_mem_valuationSubring v y, placeValue_const v y⟩⟩
  obtain ⟨x, B, x1, -, -, -, x2⟩ := dg W.X.Ω _ Y.g ∅ h1.1 Set.finite_empty
  have E := eo p Y W.X.Ω T h1 x (insert 0 B) ⟨x1, fun P u n l z m => (x2 P u (fun i => n (Finset.mem_insert_of_mem i)) l).2.2 z m⟩
  obtain ⟨𝒯, tk⟩ := tre W.X.Ω (Qb p) V _ rs (insert 0 B) (Finset.insert_nonempty _ _)
  obtain ⟨e₀, ν, k0, dk⟩ := dkx p Y Z W V hV
  have fr := auxCountIdentity p Y W.X.Ω T h1 (Qb p) V _ x rs x.2 𝒯 _ tk E _ ν (Φ e₀) dk (k0 ▸ h2 e₀) (lf_of_compactSpace_of_isOpen_stabilizer Φ h4 e₀)
  obtain ⟨j, R, g, u, T₀, r, s, -, f, -, q⟩ := spc p Y W.X.Ω T h1 (Qb p) V _ x rs x.2 𝒯 _ tk E fr
  have kd := (u R g).2 rfl
  refine ⟨T₀, f, fun C => ?_⟩
  choose l l1 l2 using s.sur
  set y : T.KK := (x - algebraMap _ _ (𝒯.c j)) / algebraMap _ _ (𝒯.ρ j)
  have o : IsOpen (((fixingSubgroup (RingAut T.KK) (insert y (l '' C))).comap Φ : Subgroup Z.E) : Set Z.E) := by
    convert ((C.finite_toSet.image l).insert y).isOpen_biInter fun z _ => h4 z
    ext e
    simp only [SetLike.mem_coe, Subgroup.mem_comap, _root_.mem_fixingSubgroup_iff, Set.mem_iInter]
    rfl
  refine ⟨⟨_, o⟩, fun e a m => ?_⟩
  replace m : ∀ z ∈ insert y (l '' C), Φ e z = z := (_root_.mem_fixingSubgroup_iff _).1 m
  have a' : W.π e • V = V := a
  have c := (u _ (gs_comap_of_fixed (Φ e) (W.π e) (h2 e).1 (smul_valuationSubring_eq_iff₂.1 a) (m y (.inl rfl)) g)).1 fun d z => by
    change Φ e (T.af d z) ∈ R ↔ Φ e z ∈ R
    rw [(h2 e).2.1, kd]
  have k : PreservesValuationSubring₃ (Φ e) R := fun z => SetLike.ext_iff.1 c z
  obtain ⟨τ, ⟨t1, t2, -⟩, t⟩ := q _ _ _ (Z.pr e) (h2 e) k fun b n => by
    have := (((ev p W.X Y.odd).1 V v).2.2.1 (W.π e)).2 b n
    rwa [a', ← MonoidHom.comp_apply, ← h6] at this
  exact ⟨τ, t1, t2, fun z n => by rw [← l2 z, t _ (l1 z), m _ (.inr ⟨z, n, rfl⟩)]⟩
theorem familyHasCurveFibres_of_curveFibresOfTowerAction : SurfaceActionWeightCriterion.N0 → SurfaceActionWeightCriterion.TowerActionOfCurve → SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace → CurveFibresOfTowerAction → FamilyHasCurveFibres := fun n0 ga uc grc =>
  n0 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ c a => c → a) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g h V v => by
    obtain ⟨T, Φ, hT⟩ := ga p Y Z W K F D π a b c d e f g h
    exact uc p Y Z W K F D π a b c d e f g V v (grc p Y Z W T Φ hT V v)
end ProPGrothendieck.CurveFamilyReduction
