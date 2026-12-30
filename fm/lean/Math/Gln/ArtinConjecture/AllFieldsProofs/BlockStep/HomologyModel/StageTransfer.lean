import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.ChangeOfRings
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.RankFactorisation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageTransferMaps
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.IdealLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

set_option maxHeartbeats 1000000 in
theorem carry_gen {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) (Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (𝔯'.R i.1)) {h : ℕ}
    (deg : Fin h → ℤ) (c : StageRingProduct 𝔯'.R)
    (s : ∀ i, (ArtinAllFields.OperatorCalculus.pi Y').X i →ₗ[StageRingProduct 𝔯'.R] (Fin h → StageRingProduct 𝔯'.R)) (t : ∀ i, (Fin h → StageRingProduct 𝔯'.R) →ₗ[StageRingProduct 𝔯'.R] (ArtinAllFields.OperatorCalculus.pi Y').X i)
    (hbs : ∀ i, blk deg i ∘ₗ s i = s i) (hbt : ∀ i, t i ∘ₗ blk deg i = t i)
    (hsd : ∀ i, Small (f'.comp 𝔯'.x) (s (i + 1) ∘ₗ ((ArtinAllFields.OperatorCalculus.pi Y').d i (i + 1)).hom))
    (hdt : ∀ i, Small (f'.comp 𝔯'.x) (((ArtinAllFields.OperatorCalculus.pi Y').d i (i + 1)).hom ∘ₗ t i))
    (hst : ∀ i, Small (f'.comp 𝔯'.x) (s i ∘ₗ t i - c • blk deg i))
    (hts : ∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : (ArtinAllFields.OperatorCalculus.pi Y').X i →ₗ[StageRingProduct 𝔯'.R] (ArtinAllFields.OperatorCalculus.pi Y').X (i - 1))
      (b : (ArtinAllFields.OperatorCalculus.pi Y').X (i + 1) →ₗ[StageRingProduct 𝔯'.R] (ArtinAllFields.OperatorCalculus.pi Y').X i), (f'.comp 𝔯'.x) e ≠ 0 ∧
      Small (f'.comp 𝔯'.x) (t i ∘ₗ s i - e • LinearMap.id - ((ArtinAllFields.OperatorCalculus.pi Y').d (i - 1) i).hom ∘ₗ a - b ∘ₗ ((ArtinAllFields.OperatorCalculus.pi Y').d i (i + 1)).hom))
    (G : Set StageIndex₂) (hG : G ∈ (StageUltrafilter₃ : Filter StageIndex₂)) (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯) (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (𝔯.R i.1))
    (β : ∀ (j : ℤ) (i : StageIndex₂), (Y' i).X j →ₛₗ[(φ.φ i).toRingHom] (Y i).X j)
    (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i))
    (hd : ∀ j j', ∀ i ∈ G, ∀ v, β j' i (((Y' i).d j j').hom v) = ((Y i).d j j').hom (β j i v))
    (𝔞 : Ideal (StageRingProduct 𝔯.R)) (h𝔞 : ∀ a, f' (𝔯'.x a) = 0 → φ.sq a ∈ 𝔞) :
    ∃ (s' : ∀ i, (ArtinAllFields.OperatorCalculus.pi Y).X i →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R))
      (t' : ∀ i, (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (ArtinAllFields.OperatorCalculus.pi Y).X i),
      (∀ i, blk deg i ∘ₗ s' i = s' i) ∧ (∀ i, t' i ∘ₗ blk deg i = t' i) ∧
      (∀ i, s' (i + 1) ∘ₗ ((ArtinAllFields.OperatorCalculus.pi Y).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ((ArtinAllFields.OperatorCalculus.pi Y).d i (i + 1)).hom ∘ₗ t' i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, s' i ∘ₗ t' i - φ.sq c • blk deg i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : (ArtinAllFields.OperatorCalculus.pi Y).X i →ₗ[StageRingProduct 𝔯.R] (ArtinAllFields.OperatorCalculus.pi Y).X (i - 1))
          (b : (ArtinAllFields.OperatorCalculus.pi Y).X (i + 1) →ₗ[StageRingProduct 𝔯.R] (ArtinAllFields.OperatorCalculus.pi Y).X i), f' (𝔯'.x e) ≠ 0 ∧
        t' i ∘ₗ s' i - φ.sq e • LinearMap.id - ((ArtinAllFields.OperatorCalculus.pi Y).d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ ((ArtinAllFields.OperatorCalculus.pi Y).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ j, ∀ i ∈ G, ∀ (v : (ArtinAllFields.OperatorCalculus.pi Y').X j) (v' : (ArtinAllFields.OperatorCalculus.pi Y).X j), v' i = β j i (v i) →
        ∀ u, s' j v' u i = φ.φ i (s j v u i)) ∧
      (∀ j, ∀ i ∈ G, ∀ (x : Fin h → StageRingProduct 𝔯'.R) (x' : Fin h → StageRingProduct 𝔯.R), (∀ u, x' u i = φ.φ i (x u i)) → t' j x' i = β j i (t j x i)) ∧
      (∀ j (v : (ArtinAllFields.OperatorCalculus.pi Y).X j) (u : Fin h), ∀ i ∉ G, s' j v u i = 0) := by
  classical
  have h1 := ind_sub_one_mem φ f' hG h𝔞
  have h𝔞' : ∀ a : StageRingProduct 𝔯'.R, (f'.comp 𝔯'.x) a = 0 → (fun i => (φ.φ i).toRingHom (a i)) ∈ 𝔞 := fun a ha => h𝔞 a ha
  refine ⟨sPhi G (fun i => (φ.φ i).toRingHom) Y' Y hβ h s,
    tPhi (β := β) G (fun i => (φ.φ i).toRingHom) Y' Y h t,
    fun i => blk_sPhi hβ deg s hbs i, fun i => tPhi_blk hβ deg t hbt i,
    fun i => sPhi_d hβ hd h𝔞' s i (hsd i), fun i => tPhi_d hβ hd h𝔞' t i (hdt i),
    fun i => sPhi_tPhi hβ h𝔞' h1 deg c s t i (hst i), fun i => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, a, b, he, hab⟩ := hts i
    exact ⟨e, trans G _ (hβ i) (β (i - 1)) a, trans G _ (hβ (i + 1)) (β i) b, he, tPhi_sPhi hβ h𝔞' h1 hd s t i e a b hab⟩
  · intro j i hi v v' hv u
    show trans G (fun i => (φ.φ i).toRingHom) (hβ j) (coordMap h _) ((cur h).toLinearMap ∘ₗ s j) v' i u = _
    erw [trans_apply _ _ _ _ _ hi, hv, bcMap_spec, ← stage_apply]; rfl
  · intro j i hi x x' hx
    show trans G (fun i => (φ.φ i).toRingHom) (fun i _ => isBaseChange_coordMap h _ i) (β j) (t j ∘ₗ (cur h).symm.toLinearMap)
      ((cur h) x') i = _
    erw [trans_apply _ _ _ _ _ hi]
    have e : (cur h) x' i = coordMap h (fun i => (φ.φ i).toRingHom) i ((cur h) x i) := funext fun u => hx u
    rw [e, bcMap_spec, ← stage_apply]; rfl
  · intro j v u i hi
    show trans G (fun i => (φ.φ i).toRingHom) (hβ j) (coordMap h _) ((cur h).toLinearMap ∘ₗ s j) v i u = 0
    erw [trans_out _ _ _ _ _ hi]; rfl

attribute [local irreducible] Ctx.katz Oper.nat Oper.zeta Num.chr Num.lev chains torRel in
theorem carry [NeZero n] {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {y : Datum n (StageRingProduct 𝔯'.R) C.S} {h : ℕ}
    (deg : Fin h → ℤ) (c : StageRingProduct 𝔯'.R)
    (s : ∀ i, (stageComplex C 𝔯' 𝔫 y.δ).X i →ₗ[StageRingProduct 𝔯'.R] (Fin h → StageRingProduct 𝔯'.R)) (t : ∀ i, (Fin h → StageRingProduct 𝔯'.R) →ₗ[StageRingProduct 𝔯'.R] (stageComplex C 𝔯' 𝔫 y.δ).X i)
    (hbs : ∀ i, blk deg i ∘ₗ s i = s i) (hbt : ∀ i, t i ∘ₗ blk deg i = t i)
    (hsd : ∀ i, Small (f'.comp 𝔯'.x) (s (i + 1) ∘ₗ ((stageComplex C 𝔯' 𝔫 y.δ).d i (i + 1)).hom))
    (hdt : ∀ i, Small (f'.comp 𝔯'.x) (((stageComplex C 𝔯' 𝔫 y.δ).d i (i + 1)).hom ∘ₗ t i))
    (hst : ∀ i, Small (f'.comp 𝔯'.x) (s i ∘ₗ t i - c • blk deg i))
    (hts : ∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : (stageComplex C 𝔯' 𝔫 y.δ).X i →ₗ[StageRingProduct 𝔯'.R] (stageComplex C 𝔯' 𝔫 y.δ).X (i - 1))
      (b : (stageComplex C 𝔯' 𝔫 y.δ).X (i + 1) →ₗ[StageRingProduct 𝔯'.R] (stageComplex C 𝔯' 𝔫 y.δ).X i), (f'.comp 𝔯'.x) e ≠ 0 ∧
      Small (f'.comp 𝔯'.x) (t i ∘ₗ s i - e • LinearMap.id - ((stageComplex C 𝔯' 𝔫 y.δ).d (i - 1) i).hom ∘ₗ a - b ∘ₗ ((stageComplex C 𝔯' 𝔫 y.δ).d i (i + 1)).hom))
    (G : Set StageIndex₂) (hG : G ∈ (StageUltrafilter₃ : Filter StageIndex₂)) (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯)
    (β : ∀ (j : ℤ) (i : StageIndex₂), (stageComplex₂ C 𝔫 𝔯' y.δ i).X j →ₛₗ[(φ.φ i).toRingHom] (stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).X j)
    (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i))
    (hd : ∀ j j', ∀ i ∈ G, ∀ v, β j' i (((stageComplex₂ C 𝔫 𝔯' y.δ i).d j j').hom v) = ((stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).d j j').hom (β j i v))
    (𝔞 : Ideal (StageRingProduct 𝔯.R)) (h𝔞 : ∀ a, f' (𝔯'.x a) = 0 → φ.sq a ∈ 𝔞) :
    ∃ (s' : ∀ i, (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R))
      (t' : ∀ i, (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i),
      (∀ i, blk deg i ∘ₗ s' i = s' i) ∧ (∀ i, t' i ∘ₗ blk deg i = t' i) ∧
      (∀ i, s' (i + 1) ∘ₗ ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∘ₗ t' i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, s' i ∘ₗ t' i - φ.sq c • blk deg i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X (i - 1))
          (b : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X (i + 1) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i), f' (𝔯'.x e) ≠ 0 ∧
        t' i ∘ₗ s' i - φ.sq e • LinearMap.id - ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ j, ∀ i ∈ G, ∀ (v : (stageComplex C 𝔯' 𝔫 y.δ).X j) (v' : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X j), v' i = β j i (v i) →
        ∀ u, s' j v' u i = φ.φ i (s j v u i)) ∧
      (∀ j, ∀ i ∈ G, ∀ (x : Fin h → StageRingProduct 𝔯'.R) (x' : Fin h → StageRingProduct 𝔯.R), (∀ u, x' u i = φ.φ i (x u i)) → t' j x' i = β j i (t j x i)) ∧
      (∀ j (v : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X j) (u : Fin h), ∀ i ∉ G, s' j v u i = 0) :=
  carry_gen f' _ deg c s t hbs hbt hsd hdt hst hts G hG 𝔯 φ _ β hβ hd 𝔞 h𝔞

end ArtinAllFieldsProofs.StageRingChange
