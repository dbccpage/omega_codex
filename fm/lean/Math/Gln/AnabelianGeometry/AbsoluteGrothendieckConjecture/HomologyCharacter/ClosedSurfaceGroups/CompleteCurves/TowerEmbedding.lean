import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.TowerEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure.towerEmbeddingOverFixedField
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure.towerEmbeddingOverFixedField
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma
export _root_.AbsoluteGrothendieck.W83.En (exists_embedding_valuationSubring_conj₂)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem towerAction_eq_act_inl (T : Pre0 A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨SemidirectProduct.inl d, h⟩ z :=
  dif_pos h

theorem tower_action_injective₂ (T : Pre0 A) {d d' : X.F} (h : d ∈ T.D) (h' : d' ∈ T.D) (e : ∀ z, T.a d z = T.a d' z) : d = d' :=
  SemidirectProduct.inl_injective (congrArg Subtype.val (T.faith (RingEquiv.ext fun z =>
    (towerAction_eq_act_inl T h z).symm.trans ((e z).trans (towerAction_eq_act_inl T h' z)))))

theorem towerAction_mul (T : Pre0 A) {d d' : X.F} (h : d ∈ T.D) (h' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  rw [towerAction_eq_act_inl T h, towerAction_eq_act_inl T h', towerAction_eq_act_inl T (T.D.mul_mem h h'), ← RingAut.mul_apply, ← map_mul]
  congr 2
  exact Subtype.ext (map_mul _ _ _)

theorem towerAction_one₂ (T : Pre0 A) (z : T.KK) : T.a 1 z = z := by
  have : (⟨SemidirectProduct.inl 1, T.D.one_mem⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [towerAction_eq_act_inl T T.D.one_mem, this, map_one]
  rfl

theorem exists_finset_fixing_subgroup_le_open (T : Pre0 A) (hG : GaloisTheoryStatement p) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) :
    ∃ B : Finset T.KK, ∀ d ∈ T.D, (∀ z ∈ B, T.a d z = z) → d ∈ N := by
  classical
  obtain ⟨hfin, -, h3, -⟩ := hG X A T N hN
  obtain ⟨B, hB⟩ := (Module.finite_def.1 hfin)
  refine ⟨B.image Subtype.val, fun d hD hd => ?_⟩
  have hall : ∀ z : T.M N, T.act ⟨SemidirectProduct.inl d, hD⟩ z = z := by
    intro z
    have hz : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (T.M N)) := hB ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact (towerAction_eq_act_inl T hD _).symm.trans (hd _ (Finset.mem_image_of_mem _ hx))
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | smul r x _ hx =>
      rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hx]
      congr 1
      exact T.fixX _ rfl r
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := h3 { T.act ⟨SemidirectProduct.inl d, hD⟩ with commutes' := hall }
  rw [tower_action_injective₂ T hD h1.1 fun z => (towerAction_eq_act_inl T hD z).trans (h2 z)]
  exact h1.2

structure towerEmbeddingOverFixedField (T : Pre0 A) (V : Subgroup X.F) (ι : T.KK →+* AlgebraicClosure (T.M V)) (π : GaM (T.M V) →* X.F) :
    Prop where
  alg : ∀ r : T.M V, ι r = algebraMap (T.M V) (AlgebraicClosure (T.M V)) r
  cont : Continuous π
  mem : ∀ γ, π γ ∈ T.D ⊓ V
  onto : ∀ d ∈ T.D ⊓ V, ∃ γ, π γ = d
  act : ∀ γ z, γ (ι z) = ι (T.a (π γ) z)
  ext : ∀ T0 : T.KK ≃+* T.KK, ∃ T1 : AlgebraicClosure (T.M V) ≃+* AlgebraicClosure (T.M V), ∀ z, T1 (ι z) = ι (T0 z)

theorem exists_towerEmbeddingOverFixedField (T : Pre0 A) (hG : GaloisTheoryStatement p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (ι : T.KK →+* AlgebraicClosure (T.M V)) (π : GaM (T.M V) →* X.F), towerEmbeddingOverFixedField T V ι π := by
  obtain ⟨-, hgal, h3, -⟩ := hG X A T V hV
  have : CharZero (T.M V) := algebraRat.charZero _
  obtain ⟨ι, e1, e2, e3, -⟩ := AbsoluteGrothendieck.W83.En.exists_embedding_valuationSubring_conj₂ (T.M V) T.KK
  have hex : ∀ γ : GaM (T.M V), ∃ d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ (ι z) = ι (T.a d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨hd0, hd⟩, -⟩ := h3 g
    exact ⟨d, hd0, fun z => by rw [hg, hd]⟩
  choose π0 hm hπ0 using hex
  have huq : ∀ (γ : GaM (T.M V)) (d : X.F), d ∈ T.D → (∀ z, γ (ι z) = ι (T.a d z)) → π0 γ = d := fun γ d hd h =>
    tower_action_injective₂ T (hm γ).1 hd fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : GaM (T.M V) →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ (T.D.mul_mem (hm γ).1 (hm γ').1) fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, towerAction_mul T (hm γ).1 (hm γ').1]
  refine ⟨ι, π, e1, ?_, hm, fun d hd => ?_, hπ0, e3⟩
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fixing_subgroup_le_open T hG N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : GaM (T.M V) | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (ι z) (ι z)
    refine Filter.mem_map.2 <| Filter.mem_of_superset
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ (hm γ).1 fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (T.act ⟨SemidirectProduct.inl d, hd.1⟩)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hd.1 fun z => (hT z).trans (congrArg ι (towerAction_eq_act_inl T hd.1 z).symm)⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (towerAction_eq_act_inl T hd.1 _).symm.trans (r.2 d hd)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
