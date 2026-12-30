import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.RootsOfUnity

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

theorem image_zpowers_eq_zpowers_map {G H : Type} [Group G] [Group H] (f : G →* H) (x : G) :
    f '' (Subgroup.zpowers x : Set G) = Subgroup.zpowers (f x) := by
  rw [← Subgroup.coe_map, MonoidHom.map_zpowers]

theorem mem_cyc_iff_towerGaloisHom_mem_closure_zpowers (hV : IsOpen (V : Set X.F)) (d : ↥(T.D ⊓ V)) (d' : X.F) :
    d' ∈ Cyc (d : X.F) ↔ ∃ e : ↥(T.D ⊓ V), (e : X.F) = d' ∧
      towerGaloisHom T V e ∈ closure (Subgroup.zpowers (towerGaloisHom T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
  have : IsGalois (T.M V) T.KK := isGalois_fixedField_tower T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₃ T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hce : Topology.IsClosedEmbedding (Subtype.val : ↥(T.D ⊓ V) → X.F) :=
    (ga_closedInf T V hV).isClosedEmbedding_subtypeVal
  have hφ : Topology.IsClosedEmbedding (towerGaloisHom T V) :=
    (continuous_towerGaloisHom T V).isClosedEmbedding (towerGaloisHom_injective T V)
  have e1 : ((Subgroup.zpowers (d : X.F) : Subgroup X.F) : Set X.F) =
      Subtype.val '' (Subgroup.zpowers d : Set ↥(T.D ⊓ V)) :=
    (image_zpowers_eq_zpowers_map (T.D ⊓ V).subtype d).symm
  have e2 := image_zpowers_eq_zpowers_map (towerGaloisHom T V) d
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, e1, hce.closure_image_eq, ← e2,
    hφ.closure_image_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, rfl, ⟨e, he, rfl⟩⟩
  · rintro ⟨e, rfl, ⟨e', he', hee⟩⟩
    exact ⟨e, (towerGaloisHom_injective T V hee) ▸ he', rfl⟩

theorem exists_closure_zpowers_eq_place_stabilizer (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ d : ↥(T.D ⊓ V), T.Gen V O d ∧
      ∀ σ : T.KK ≃ₐ[T.M V] T.KK, σ ∈ closure (Subgroup.zpowers (towerGaloisHom T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) ↔
        ∀ z : T.KK, z ∈ O.1 ↔ σ z ∈ O.1 := by
  have := finiteDimensional_ratFunc_fixedField₃ T hV
  have := isGalois_fixedField_tower T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_fixedFieldPlace_and_par T V hV O
  obtain ⟨νg, hν1, hν2⟩ := placeStabiliserProP_holds (Qb p) (T.M V) p T.KK (algClosureRootOfUnity p) O.1 (fixedFieldPlace T V O) t
    (proP_galoisGroup_tower T V hV) (fun a => ⟨epsK_isPrimitiveRoot p a, epsK_succ_pow p a⟩) rfl ht
  obtain ⟨d, rfl⟩ := towerGaloisHom_surjective T V hV νg
  refine ⟨d, ⟨fun d' => ?_, fun t' s k ht' hs => ?_⟩, hν1⟩
  · rw [mem_cyc_iff_towerGaloisHom_mem_closure_zpowers T V hV]
    constructor
    · rintro ⟨e, rfl, he⟩
      refine ⟨e.2.2, e.2.1, fun z => ?_⟩
      rw [(hν1 _).mp he z, towerGaloisHom_apply]
    · rintro ⟨hdV, hdD, hm⟩
      refine ⟨⟨d', hdD, hdV⟩, rfl, (hν1 _).mpr fun z => ?_⟩
      rw [towerGaloisHom_apply]; exact hm z
  · rw [valuation_eq_of_par T V ht' hpar] at hs
    have := hν2 s k hs
    rwa [towerGaloisHom_apply] at this

end
end AbsoluteGrothendieck.CrossedProductTowers.GA
