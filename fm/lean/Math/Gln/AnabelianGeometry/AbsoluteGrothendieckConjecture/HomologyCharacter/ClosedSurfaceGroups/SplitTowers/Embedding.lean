import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.ClosureEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Points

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
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding.lnA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding.lnA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma
export _root_.AbsoluteGrothendieck.W83.En (exists_embedding_valuationSubring_conj₂)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma


section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable {X : Base p} {A : Arith X} (T : Pre0 A)
def lnA (hE : T.E = ⊤) : X.F →* RingAut T.KK :=
  T.act.comp (SemidirectProduct.inl.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _)

theorem mem_geometric_of_eq_top (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := show _ ∈ T.E from hE ▸ Subgroup.mem_top _

theorem geometricAct_eq_fullAction (hE : T.E = ⊤) (d : X.F) (z : T.KK) : T.a d z = lnA T hE d z := dif_pos (mem_geometric_of_eq_top T hE d)

theorem eq_of_fullAction_eq₂ (hE : T.E = ⊤) {d d' : X.F} (h : ∀ z, lnA T hE d z = lnA T hE d' z) : d = d' :=
  SemidirectProduct.inl_injective (congrArg Subtype.val (T.faith (RingEquiv.ext h)))

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
theorem fullAction_mul (hE : T.E = ⊤) (d d' : X.F) (z : T.KK) : lnA T hE (d * d') z = lnA T hE d (lnA T hE d' z) := by
  rw [map_mul]; rfl

theorem mem_fixedField_iff_fullAction₂ (hE : T.E = ⊤) (V : Subgroup X.F) (z : T.KK) : z ∈ T.M V ↔ ∀ d ∈ V, lnA T hE d z = z :=
  ⟨fun h d hd => geometricAct_eq_fullAction T hE d z ▸ h d ⟨mem_geometric_of_eq_top T hE d, hd⟩, fun h d hd => (geometricAct_eq_fullAction T hE d z).trans (h d hd.2)⟩

theorem exists_finset_fullAction_fixing_mem (hG : GaloisTheoryStatement p) (hE : T.E = ⊤) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) :
    ∃ B : Finset T.KK, ∀ d : X.F, (∀ z ∈ B, lnA T hE d z = z) → d ∈ N := by
  classical
  obtain ⟨hfin, -, h3, -⟩ := hG X A T N hN
  obtain ⟨B, hB⟩ := (Module.finite_def.1 hfin)
  refine ⟨B.image Subtype.val, fun d hd => ?_⟩
  have hall : ∀ z : T.M N, lnA T hE d z = z := by
    intro z
    have hz : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (T.M N)) := hB ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact hd _ (Finset.mem_image_of_mem _ hx)
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | smul r x _ hx =>
      rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hx]
      congr 1
      exact T.fixX _ rfl r
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := h3 { lnA T hE d with commutes' := hall }
  rw [eq_of_fullAction_eq₂ T hE (d := d) (d' := d') fun z => (h2 z).trans (geometricAct_eq_fullAction T hE d' z)]
  exact h1.2

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X} (T : Pre0 A)
theorem exists_embedding_algebraicClosure_galois_proj (hG : CrossedProductTowers.GaloisTheoryStatement p) (hE : T.E = ⊤) :
    ∃ (ι : T.KK →+* AlgebraicClosure (T.M ⊤)) (π : GaM (T.M ⊤) →* X.F),
      (∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ γ z, γ (ι z) = ι (lnA T hE (π γ) z)) ∧
      (∀ T0 : T.KK ≃+* T.KK, ∃ T1 : AlgebraicClosure (T.M ⊤) ≃+* AlgebraicClosure (T.M ⊤),
        ∀ z, T1 (ι z) = ι (T0 z)) ∧
      ∀ O O' : ValuationSubring (AlgebraicClosure (T.M ⊤)), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : GaM (T.M ⊤), π γ = 1 ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  obtain ⟨-, hgal, h3, -⟩ := hG X A T ⊤ isOpen_univ
  have : CharZero (T.M ⊤) := algebraRat.charZero _
  obtain ⟨ι, e1, e2, e3, e5⟩ := exists_embedding_valuationSubring_conj₂ (T.M ⊤) T.KK
  have hex : ∀ γ : GaM (T.M ⊤), ∃ d : X.F, ∀ z, γ (ι z) = ι (lnA T hE d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨-, hd⟩, -⟩ := h3 g
    exact ⟨d, fun z => by rw [hg, hd, geometricAct_eq_fullAction]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : GaM (T.M ⊤)) (d : X.F), (∀ z, γ (ι z) = ι (lnA T hE d z)) → π0 γ = d := fun γ d h =>
    eq_of_fullAction_eq₂ T hE fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : GaM (T.M ⊤) →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, fullAction_mul]
  have h1' : ∀ γ : GaM (T.M ⊤), (∀ z, γ (ι z) = ι z) → π γ = 1 := fun γ h => huq γ 1 fun z => by rw [h, map_one]; rfl
  refine ⟨ι, π, e1, ?_, fun d => ?_, hπ0, e3, fun O O' h => ?_⟩
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fullAction_fixing_mem T hG hE N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : GaM (T.M ⊤) | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => open_eval (F := T.M ⊤) (ι z) fun w => w = ι z
    refine Filter.mem_map.2 <| Filter.mem_of_superset 
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (lnA T hE d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (mem_fixedField_iff_fullAction₂ T hE ⊤ _).1 r.2 d (Subgroup.mem_top d)
  · obtain ⟨γ, h6, h7⟩ := e5 O O' h
    exact ⟨γ, h1' γ h6, h7⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma
end
