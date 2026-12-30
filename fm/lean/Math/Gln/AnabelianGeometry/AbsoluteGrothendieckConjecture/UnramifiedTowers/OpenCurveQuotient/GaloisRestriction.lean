import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.FunctionFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.OpenSubgroupWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.PowerRootsAtPlace

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CurveHodgeTateWeights.R.Ctx p} {A : CurveHodgeTateWeights.R.Arith X} (T : CurveHodgeTateWeights.R.Pre0 A)

theorem key_exists_restriction_eq_tower_action {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {Ω : Type} [Field Ω] (u w : T.KK →+* Ω)
    (h : ∀ z ∈ T.M V, w z = u z) : ∃ d ∈ T.D ⊓ V, ∀ z : T.KK, w z = u (T.a d z) := by
  have hn := normal_tower_over_fixedField₃ T V
  letI : Algebra T.KK Ω := u.toAlgebra
  let w' : T.KK →ₐ[T.M V] Ω := { w with commutes' := fun r => h r r.2 }
  obtain ⟨d, ⟨h1, h2⟩, -⟩ := existsUnique_mem_inf_eq_towerAlgEquiv T V hV (w'.restrictNormal' T.KK)
  refine ⟨d, h1, fun z => ?_⟩
  rw [← h2]
  exact (w'.restrictNormal_commutes T.KK z).symm

theorem exists_generator_agree_up_to_action {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : ∃ y : T.KK, ∀ (Ω : Type) [Field Ω]
    (u w : T.KK →+* Ω), (∀ c : Qb p, w (algebraMap (Qb p) T.KK c) = u (algebraMap (Qb p) T.KK c)) →
    w T.x = u T.x → w y = u y → ∃ d ∈ T.D ⊓ V, ∀ z : T.KK, w z = u (T.a d z) := by
  have := finiteDimensional_fixedField_of_isOpen₆ T hV
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc (Qb p)) (T.M V)
  exact ⟨y, fun Ω _ u w h1 h2 h3 => key_exists_restriction_eq_tower_action T hV u w fun z hz =>
    CurveSurfaceGroup.as_ext (w.comp (algebraMap (T.M V) T.KK)) (u.comp (algebraMap (T.M V) T.KK)) hy h1 h2 h3 ⟨z, hz⟩⟩

theorem exists_continuous_galois_restriction : ∃ (ι : T.KK →+* AlgebraicClosure (T.M ⊤)) (φ : GaM (T.M ⊤) →* X.F),
    (∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) ∧ Continuous φ ∧ φ.range = T.D ∧
    ∀ (γ : GaM (T.M ⊤)) (z : T.KK), γ (ι z) = ι (T.a (φ γ) z) := by
  have hgal := isGalois_tower_over_fixedField₃ T ⊤
  have : CharZero (T.M ⊤) := algebraRat.charZero _
  obtain ⟨ι, e1, -, e3, -⟩ := W83.En.exists_embedding_valuationSubring_conj₂ (T.M ⊤) T.KK
  have hM : ∀ (γ : GaM (T.M ⊤)), ∀ z ∈ T.M ⊤, γ (ι z) = ι z := fun γ z hz => by
    have h : ι z = _ := e1 ⟨z, hz⟩
    rw [h, AlgEquiv.commutes]
  have hex : ∀ γ : GaM (T.M ⊤), ∃ d ∈ T.D ⊓ ⊤, ∀ z : T.KK, γ (ι z) = ι (T.a d z) := fun γ =>
    key_exists_restriction_eq_tower_action T isOpen_univ ι (γ.toRingEquiv.toRingHom.comp ι) (hM γ)
  choose φ0 hD hφ using hex
  have huq : ∀ (γ : GaM (T.M ⊤)), ∀ d ∈ T.D, (∀ z, γ (ι z) = ι (T.a d z)) → φ0 γ = d := fun γ d hd h =>
    galoisTowerAction_faithful T (hD γ).1 hd fun z => ι.injective ((hφ γ z).symm.trans (h z))
  let φ : GaM (T.M ⊤) →* X.F := MonoidHom.mk' φ0 fun γ γ' => huq _ _ (T.D.mul_mem (hD γ).1 (hD γ').1) fun z => by
    rw [AlgEquiv.mul_apply, hφ, hφ, galoisTowerAction_mul T (hD γ).1 (hD γ').1]
  refine ⟨ι, φ, e1, ?_, le_antisymm ?_ fun d hd => ?_, hφ⟩
  · refine continuous_of_continuousAt_one φ fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨y, hy⟩ := exists_generator_agree_up_to_action T (V := N.toSubgroup) N.isOpen
    refine Filter.mem_map.2 <| Filter.mem_of_superset (CurveSurfaceGroup.as_open_fix (L := T.M ⊤) (ι y)) fun γ hγ => hW1 (hN ?_)
    obtain ⟨d, h1, h2⟩ := hy _ ι (γ.toRingEquiv.toRingHom.comp ι)
      (fun c => hM γ _ fun d hd => galoisTowerAction_algebraMap_const T hd.1 c) (hM γ _ fun d hd => galoisTowerAction_algebraMap_ratFunc T hd.1 _) hγ
    show φ0 γ ∈ N.toSubgroup
    rw [huq γ d h1.1 h2]
    exact h1.2
  · rintro _ ⟨γ, rfl⟩
    exact (hD γ).1
  · obtain ⟨T1, hT⟩ := e3 (towerActionRingEquiv₂ T hd)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hd fun z => (hT z).trans (congrArg ι (towerActionRingEquiv_apply₂ T hd z))⟩
    rw [← e1]
    exact (hT _).trans (congrArg ι ((towerActionRingEquiv_apply₂ T hd _).trans (r.2 d ⟨hd, trivial⟩)))

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
