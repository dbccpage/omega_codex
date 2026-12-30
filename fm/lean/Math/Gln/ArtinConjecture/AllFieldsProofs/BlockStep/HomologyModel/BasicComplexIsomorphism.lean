import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteDimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

theorem rankAt_iso {A : Type} [CommRing A] {k : Type} [Field k] {x : A →+* k} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Y') {j : ℤ} {r : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt x (𝟙 Y) j r) : ArtinAllFields.OperatorCalculus.RankAt x (𝟙 Y') j r := by
  obtain ⟨h, hu, a, b, s, t, hm⟩ := h
  refine ⟨h, hu, e.inv.f j ≫ a ≫ e.hom.f (j - 1), e.inv.f (j + 1) ≫ b ≫ e.hom.f j, e.inv.f j ≫ s, t ≫ e.hom.f j, ?_⟩
  let L : (Y.X j ⟶ Y.X j) →ₗ[A] (Y'.X j ⟶ Y'.X j) :=
    { toFun := fun g => e.inv.f j ≫ g ≫ e.hom.f j
      map_add' := fun g g' => by simp [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c g => by simp [Linear.smul_comp, Linear.comp_smul] }
  have hL := Submodule.mem_map_of_mem (f := L) hm
  rw [Submodule.map_smul''] at hL
  replace hL := Submodule.smul_mono le_rfl le_top hL
  convert hL using 1
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    HomologicalComplex.id_f, Category.id_comp, Category.assoc]
  have h1 : e.inv.f j ≫ e.hom.f j = 𝟙 _ := by rw [← HomologicalComplex.comp_f, e.inv_hom_id, HomologicalComplex.id_f]
  rw [h1, ← e.hom.comm (j - 1) j, e.inv.comm_assoc j (j + 1)]

theorem piMap_comp {I : Type} {A : I → Type} [∀ i, CommRing (A i)] {Y Y' Y'' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (A i)} (f : ∀ i, Y i ⟶ Y' i)
    (g : ∀ i, Y' i ⟶ Y'' i) : ArtinAllFields.OperatorCalculus.piMap f ≫ ArtinAllFields.OperatorCalculus.piMap g = ArtinAllFields.OperatorCalculus.piMap fun i => f i ≫ g i := by
  ext n : 1
  exact (ArtinAllFields.OperatorCalculus.piMod.map_comp (fun i => (f i).f n) (fun i => (g i).f n)).symm

theorem piMap_id {I : Type} {A : I → Type} [∀ i, CommRing (A i)] (Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (A i)) :
    (ArtinAllFields.OperatorCalculus.piMap fun i => 𝟙 (Y i)) = 𝟙 (ArtinAllFields.OperatorCalculus.pi Y) := by
  ext n : 1
  exact ArtinAllFields.OperatorCalculus.piMod.map_id (fun i => (Y i).X n)

def piIso {I : Type} {A : I → Type} [∀ i, CommRing (A i)] {Y Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (A i)} (e : ∀ i, Y i ≅ Y' i) :
    ArtinAllFields.OperatorCalculus.pi Y ≅ ArtinAllFields.OperatorCalculus.pi Y' where
  hom := ArtinAllFields.OperatorCalculus.piMap fun i => (e i).hom
  inv := ArtinAllFields.OperatorCalculus.piMap fun i => (e i).inv
  hom_inv_id := by rw [piMap_comp]; simp only [Iso.hom_inv_id]; exact piMap_id Y
  inv_hom_id := by rw [piMap_comp]; simp only [Iso.inv_hom_id]; exact piMap_id Y'

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

set_option maxHeartbeats 1600000 in
def isoBasic (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) :
    ArtinAllFields.OperatorCalculus.pi (fun i : StageIndex₂ => (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).obj (𝔫.basic (𝔯.R i.1) (C.D.lev C.S i.2) (𝔯.R i.1)))
      ≅ stageComplex C 𝔯 𝔫 δ := by
  let tr : ∀ i : StageIndex₂, Rep.trivial (𝔯.R i.1) Unit (𝔯.R i.1) ≅ Rep.trivial (𝔯.R i.1) Unit (Unit →₀ 𝔯.R i.1) := fun i =>
    { hom := Rep.ofHom ⟨(Finsupp.uniqueLinearEquiv (𝔯.R i.1) (𝔯.R i.1) ()).symm.toLinearMap, fun g => rfl⟩
      inv := Rep.ofHom ⟨(Finsupp.uniqueLinearEquiv (𝔯.R i.1) (𝔯.R i.1) ()).toLinearMap, fun g => rfl⟩
      hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
        simp [Rep.hom_comp, Rep.hom_ofHom, Rep.hom_id]))
      inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
        simp [Rep.hom_comp, Rep.hom_ofHom, Rep.hom_id])) }
  let e : ∀ i : StageIndex₂, (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).obj (𝔫.basic (𝔯.R i.1) (C.D.lev C.S i.2) (𝔯.R i.1)) ≅
      (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).obj (V₀ C 𝔯 𝔫 i) := fun i =>
    (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).mapIso ((ArtinAllFields.EF.Sh.ind _).mapIso (tr i))
  exact piIso e

theorem rankAt_stageComplex (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered)
    (disc : f' (𝔯'.x y.disc) ≠ 0) : ∃ r : ℤ →₀ ℕ, ∀ j, ArtinAllFields.OperatorCalculus.RankAt (f'.comp 𝔯'.x) (𝟙 (stageComplex C 𝔯' 𝔫 y.δ)) j (r j) := by
  obtain ⟨r, hr⟩ := Ctx.finite_basic C f' 𝔫 pos ch ok nb disc
  exact ⟨r, fun j => rankAt_iso (isoBasic C 𝔫 𝔯' y.δ) (hr j)⟩

end ArtinAllFieldsProofs.StageRingChange
