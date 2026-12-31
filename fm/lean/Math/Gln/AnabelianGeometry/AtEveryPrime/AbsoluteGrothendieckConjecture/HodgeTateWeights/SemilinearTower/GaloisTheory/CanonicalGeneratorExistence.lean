import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.CanonicalGeneratorExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.ProPGaloisGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Places

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem mem_cyc_iff_mem_closure_zpowers₃_atEveryPrime (hV : IsOpen (V : Set X.F)) (d : ↥(T.D ⊓ V)) (d' : X.F) :
    d' ∈ Cyc (d : X.F) ↔ ∃ e : ↥(T.D ⊓ V), (e : X.F) = d' ∧
      toTowerGaloisGroupAtEveryPrime T V e ∈ closure (Subgroup.zpowers (toTowerGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₃_atEveryPrime T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₄_atEveryPrime T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hce : Topology.IsClosedEmbedding (Subtype.val : ↥(T.D ⊓ V) → X.F) :=
    (ga_closedInf_atEveryPrime T V hV).isClosedEmbedding_subtypeVal
  have hφ : Topology.IsClosedEmbedding (toTowerGaloisGroupAtEveryPrime T V) :=
    (continuous_toTowerGaloisGroup_atEveryPrime T V).isClosedEmbedding (toTowerGaloisGroup_injective_atEveryPrime T V)
  have e1 : ((Subgroup.zpowers (d : X.F) : Subgroup X.F) : Set X.F) =
      Subtype.val '' (Subgroup.zpowers d : Set ↥(T.D ⊓ V)) :=
    (image_zpowers_eq_zpowers (T.D ⊓ V).subtype d).symm
  have e2 := image_zpowers_eq_zpowers (toTowerGaloisGroupAtEveryPrime T V) d
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, e1, hce.closure_image_eq, ← e2,
    hφ.closure_image_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, rfl, ⟨e, he, rfl⟩⟩
  · rintro ⟨e, rfl, ⟨e', he', hee⟩⟩
    exact ⟨e, (toTowerGaloisGroup_injective_atEveryPrime T V hee) ▸ he', rfl⟩

theorem exists_generator_place_stabiliser_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ d : ↥(T.D ⊓ V), T.Gen V O d ∧
      ∀ σ : T.KK ≃ₐ[T.M V] T.KK, σ ∈ closure (Subgroup.zpowers (toTowerGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) ↔
        ∀ z : T.KK, z ∈ O.1 ↔ σ z ∈ O.1 := by
  have := finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV
  have := isGalois_tower_over_fixedField₃_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_and_parameter₂_atEveryPrime T V hV O
  obtain ⟨νg, hν1, hν2⟩ := placeStabiliserProP_holds (Qb p) (T.M V) p T.KK (algClosureRootOfUnity p) O.1 (placeUnderFixedField₂AtEveryPrime T V O) t
    (proP_towerGaloisGroup_atEveryPrime T V hV) (fun a => ⟨isPrimitiveRoot_epsK₃ p a, epsK_succ_pow_prime₂ p a⟩) rfl ht
  obtain ⟨d, rfl⟩ := toTowerGaloisGroup_surjective_atEveryPrime T V hV νg
  refine ⟨d, ⟨fun d' => ?_, fun t' s k ht' hs => ?_⟩, hν1⟩
  · rw [mem_cyc_iff_mem_closure_zpowers₃_atEveryPrime T V hV]
    constructor
    · rintro ⟨e, rfl, he⟩
      refine ⟨e.2.2, e.2.1, fun z => ?_⟩
      rw [(hν1 _).mp he z, toTowerGaloisGroup_apply_atEveryPrime]
    · rintro ⟨hdV, hdD, hm⟩
      refine ⟨⟨d', hdD, hdV⟩, rfl, (hν1 _).mpr fun z => ?_⟩
      rw [toTowerGaloisGroup_apply_atEveryPrime]; exact hm z
  · rw [valuation_eq_of_parameter₃_atEveryPrime T V ht' hpar] at hs
    have := hν2 s k hs
    rwa [toTowerGaloisGroup_apply_atEveryPrime] at this

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
