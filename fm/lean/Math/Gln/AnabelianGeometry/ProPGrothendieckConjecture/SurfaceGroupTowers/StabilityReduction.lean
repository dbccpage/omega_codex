import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SemilinearAdjoin
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.SemilinearAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q]
theorem map_eq_one_iff_fixes_subtower {T T1 : BranchedGaloisCover k Q} (R : TowerInAlgebraicClosure₂ T) (θ : T1.KK →ₐ[k] T.KK) (hθ : T1.Mor T θ) (γ : GaM R.M) :
    R.π γ = 1 ↔ ∀ z, γ (R.ι (θ z)) = R.ι (θ z) := by
  refine ⟨fun h z => by rw [← R.eqv, h, map_one]; rfl, fun h => T1.inj ?_⟩
  rw [map_one]
  refine RingEquiv.ext fun z => θ.injective (R.ι.injective ?_)
  show R.ι (θ _) = R.ι (θ z)
  rw [hθ, R.eqv, h]
theorem keeps_tower_of_keeps_subtower {T T1 : BranchedGaloisCover k Q} (R : TowerInAlgebraicClosure₂ T) (θ : T1.KK →ₐ[k] T.KK) (hθ : T1.Mor T θ) (s : RingAut (AlgebraicClosure R.M))
    (hM : ∀ m, ∃ m', s (algebraMap R.M _ m) = algebraMap R.M _ m') (h1 : ∀ z, ∃ z', s (R.ι (θ z)) = R.ι (θ z'))
    (w : AlgebraicClosure R.M) (hw : w ∈ Set.range R.ι) : s w ∈ Set.range R.ι := by
  refine (R.img _).2 fun γ hγ => ?_
  let γ' : GaM R.M := AlgEquiv.ofRingEquiv (f := (s.trans γ.toRingEquiv).trans s.symm) fun m => by
    obtain ⟨m', h⟩ := hM m
    show s.symm (γ (s _)) = _
    rw [h, γ.commutes, ← h, RingEquiv.symm_apply_apply]
  have e : ∀ z, s (γ' z) = γ (s z) := fun z => s.apply_symm_apply _
  have h2 : R.π γ' = 1 := (map_eq_one_iff_fixes_subtower R θ hθ γ').2 fun z => s.injective (by
    obtain ⟨z', h⟩ := h1 z
    rw [e, h, (map_eq_one_iff_fixes_subtower R θ hθ γ).1 hγ])
  rw [← e, (R.img w).1 hw γ' h2]
end
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem surfaceTowerSolutionStable_of_fullTowerH2Character (hO : openSubgroupsFiniteConstants p) (hI : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q) (hK : fullTowerSemilinearStable p Q a b)
    (hC : fullTowerH2Character p Q a b) : SurfaceTowerSolutionStable p Q a b := by
  classical
  rintro hS T K1 ⟨T1, θ, hF, hθ, rfl⟩
  obtain ⟨B1, hB1, -⟩ := hI T1
  refine ⟨fun B B' => ?_, ?_⟩
  · obtain ⟨R⟩ := (hR T).1
    have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap (Qb p) R.M).injective
    have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := R.M)
    obtain ⟨V⟩ : Nonempty (Place (Qb p) R.M) := inferInstance
    obtain ⟨O, hV⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure R.M) V.1
    obtain ⟨G, s, hG, -, hs, -, hB, -⟩ := CurveSurfaceGroup.semilinear_action_closure_holds p R.M (AlgebraicClosure R.M) ∅ ((B ∪ B' ∪ B1.image θ).image R.ι) V O ⊤ hV
      isOpen_univ
    obtain ⟨c, hc⟩ := hO.2 G hG
    have cst : ∀ x, R.ι (algebraMap (Qb p) T.KK x) = algebraMap R.M _ (algebraMap (Qb p) R.M x) := fun x => by
      rw [← R.j.commutes, R.ovr]
    have fx' : ∀ (σ : G), ∀ z ∈ B ∪ B' ∪ B1.image θ, s σ (R.ι z) = R.ι z := fun σ z hz => hB σ _ (Finset.mem_image_of_mem _ hz)
    have inv : ∀ (σ : G) w, s σ⁻¹ (s σ w) = w := fun σ w => by
      rw [map_inv]; exact (s σ).symm_apply_apply w
    have k1 : ∀ (σ : G) z, ∃ z', s σ (R.ι (θ z)) = R.ι (θ z') := fun σ z => by
      have hc' : ∀ x, s σ ((R.ι.comp (θ : T1.KK →+* T.KK)) (algebraMap (Qb p) T1.KK x)) =
          (R.ι.comp (θ : T1.KK →+* T.KK)) (algebraMap (Qb p) T1.KK ((σ : padicAbsGaloisGroup p).toRingEquiv x)) := fun x => by
        show s σ (R.ι (θ _)) = R.ι (θ _)
        rw [θ.commutes, θ.commutes, cst, cst, hs.1]
        rfl
      obtain ⟨z', h⟩ := (hK hS T1 _ (R.ι.comp (θ : T1.KK →+* T.KK)) (s σ) _ hF hc' (fun w => by
        rw [← hB1]
        exact semilinear_keeps_adjoin _ _ _ _ hc' (fun z hz => fx' σ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))) w) _).2 ⟨z, rfl⟩
      exact ⟨z', h.symm⟩
    have k2 : ∀ (σ : G) w, w ∈ Set.range R.ι → s σ w ∈ Set.range R.ι := fun σ => keeps_tower_of_keeps_subtower R θ hθ _ (hs.2.1 σ) (k1 σ)
    have k3 : ∀ (σ : G) w, w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range → s σ w ∈ (algebraMap R.M _).range := by
      rintro σ _ ⟨m, rfl⟩
      obtain ⟨m', h⟩ := hs.2.1 σ m
      exact ⟨m', h.symm⟩
    refine ⟨c, fun σ hσ => ?_⟩
    let σ' : G := ⟨σ, hc σ hσ⟩
    obtain ⟨τ, κ, t1, t2, -⟩ := (hL T T R R).1 (s σ') (fun w => ⟨fun h => inv σ' w ▸ k3 σ'⁻¹ _ h, k3 σ' w⟩)
      (fun w => ⟨fun h => inv σ' w ▸ k2 σ'⁻¹ _ h, k2 σ' w⟩)
    have ov : ∀ D : Finset T.KK, D ⊆ B ∪ B' → T.LiesOverWithActionFixing σ τ κ D := fun D hD =>
      ⟨fun x => R.ι.injective (by rw [t1, cst, cst, hs.1]), t2,
        fun z hz => R.ι.injective (by rw [t1, fx' _ _ (Finset.mem_union_left _ (hD hz))])⟩
    exact ⟨τ, τ, κ, ov _ Finset.subset_union_left, ov _ Finset.subset_union_right, trivial⟩
  · obtain ⟨B2, hB2⟩ := hC hS T1 hF
    refine ⟨(B1 ∪ B2).image θ, fun σ τ κ h => ?_⟩
    have hc' : ∀ x, τ ((θ : T1.KK →+* T.KK) (algebraMap (Qb p) T1.KK x)) =
        (θ : T1.KK →+* T.KK) (algebraMap (Qb p) T1.KK (σ.toRingEquiv x)) := fun x => by
      show τ (θ _) = θ _
      rw [θ.commutes, θ.commutes, h.1]
      rfl
    have hk : ∀ z, τ z ∈ θ.fieldRange ↔ z ∈ θ.fieldRange := hK hS T1 _ (θ : T1.KK →+* T.KK) τ _ hF hc' fun w => by
      rw [← hB1]
      exact semilinear_keeps_adjoin _ _ _ _ hc' (fun z hz => h.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz))) w
    obtain ⟨τ1, -, h1⟩ := exists_restrict_ov_subtower T T1 θ hθ σ τ κ _ B2 hk h
      fun z hz => Finset.mem_image_of_mem _ (Finset.mem_union_right _ hz)
    exact ⟨hk, hB2 σ τ1 κ h1⟩
end ProPGrothendieck
