import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.LinearMapBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.ChangeOfRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

section
variable {I : Type} [DecidableEq I] (G : Set I) [DecidablePred (· ∈ G)] {R : I → Type} [∀ i, CommRing (R i)]
  {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]

def ind (R : I → Type) [∀ i, CommRing (R i)] : ∀ i, R i := fun i => if i ∈ G then 1 else 0

def restr (F : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i)) : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i) := ind G R • F

theorem restr_apply (F : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i)) (v : ∀ i, M i) (i : I) :
    restr G F v i = if i ∈ G then F v i else 0 := by
  simp only [restr, ind, LinearMap.smul_apply, Pi.smul_apply']; split_ifs <;> simp

end

section transport
variable {I : Type} [DecidableEq I] (G : Set I) [DecidablePred (· ∈ G)] {R' R : I → Type} [∀ i, CommRing (R' i)]
  [∀ i, CommRing (R i)] (ψ : ∀ i, R' i →+* R i) (Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R' i)) (Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i))
  {β : ∀ (j : ℤ) (i : I), (Y' i).X j →ₛₗ[ψ i] (Y i).X j} (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i)) (h : ℕ)

def sPhi (s : ∀ j, (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (Fin h → ∀ i, R' i)) (j : ℤ) :
    (∀ i, (Y i).X j) →ₗ[∀ i, R i] (Fin h → ∀ i, R i) :=
  (cur h).symm.toLinearMap ∘ₗ trans G ψ (hβ j) (coordMap h ψ) ((cur h).toLinearMap ∘ₗ s j)

def tPhi (t : ∀ j, (Fin h → ∀ i, R' i) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j)) (j : ℤ) :
    (Fin h → ∀ i, R i) →ₗ[∀ i, R i] (∀ i, (Y i).X j) :=
  trans G ψ (fun i _ => isBaseChange_coordMap h ψ i) (β j) (t j ∘ₗ (cur h).symm.toLinearMap) ∘ₗ (cur h).toLinearMap

end transport

section transport2
variable {I : Type} [DecidableEq I] {G : Set I} [DecidablePred (· ∈ G)] {R' R : I → Type} [∀ i, CommRing (R' i)]
  [∀ i, CommRing (R i)] {ψ : ∀ i, R' i →+* R i} {Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R' i)} {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i)}
  {β : ∀ (j : ℤ) (i : I), (Y' i).X j →ₛₗ[ψ i] (Y i).X j}

variable (Y) in
def piD (j j' : ℤ) : (∀ i, (Y i).X j) →ₗ[∀ i, R i] (∀ i, (Y i).X j') where
  toFun v i := ((Y i).d j j').hom (v i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem stage_piDifferential (j j' : ℤ) (i : I) : stage (piD Y j j') i = ((Y i).d j j').hom := by
  ext m; simp [stage, piD]

theorem stage_restr {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (R i) (N i)] (F : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i)) (i : I) :
    stage (restr G F) i = if i ∈ G then stage F i else 0 := by
  ext m; simp only [stage, LinearMap.coe_mk, AddHom.coe_mk, restr_apply]; split_ifs <;> rfl

theorem trans_d (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i)) {j j' : ℤ}
    (hd : ∀ i ∈ G, ∀ v, β j' i (((Y' i).d j j').hom v) = ((Y i).d j j').hom (β j i v)) :
    trans G ψ (hβ j) (β j') (piD Y' j j') = restr G (piD Y j j') := by
  refine trans_eq _ _ _ _ (fun i hi m => ?_) (fun i hi => ?_)
  · rw [stage_restr, if_pos hi, stage_piDifferential, stage_piDifferential, hd i hi]
  · rw [stage_restr, if_neg hi]

theorem trans_comp_restr {M' N' M N : I → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module (R' i) (M' i)] [∀ i, AddCommGroup (N' i)]
    [∀ i, Module (R' i) (N' i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (R i) (N i)] {P : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module (R i) (P i)]
    {γ : ∀ i, M' i →ₛₗ[ψ i] M i} (hγ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (γ i)) (ε : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (D : (∀ i, P i) →ₗ[∀ i, R i] (∀ i, M i)) :
    trans G ψ hγ ε F ∘ₗ restr G D = trans G ψ hγ ε F ∘ₗ D := by
  ext v : 1
  exact trans_apply_eq hγ ε F fun i hi => by rw [restr_apply, if_pos hi]

theorem restr_comp_trans {M' N' M N : I → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module (R' i) (M' i)] [∀ i, AddCommGroup (N' i)]
    [∀ i, Module (R' i) (N' i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (R i) (N i)] {P : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module (R i) (P i)]
    {γ : ∀ i, M' i →ₛₗ[ψ i] M i} (hγ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (γ i)) (ε : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (D : (∀ i, N i) →ₗ[∀ i, R i] (∀ i, P i)) :
    restr G D ∘ₗ trans G ψ hγ ε F = D ∘ₗ trans G ψ hγ ε F := by
  ext v i : 2
  simp only [LinearMap.comp_apply, restr_apply]
  split_ifs with hi
  · rfl
  · rw [stage_apply D, trans_out _ _ _ _ _ hi, map_zero]

theorem restr_sub_mem {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (R i) (N i)] {𝔞 : Ideal (∀ i, R i)} (h : ind G R - 1 ∈ 𝔞) (F : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i)) :
    restr G F - F ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  have : restr G F - F = (ind G R - 1) • F := by rw [restr, sub_smul, one_smul]
  rw [this]; exact Submodule.smul_mem_smul h Submodule.mem_top

end transport2

attribute [local irreducible] ArtinAllFieldsProofs.StageRingChange.trans restr

section transport3
variable {I : Type} [DecidableEq I] {G : Set I} [DecidablePred (· ∈ G)] {R' R : I → Type} [∀ i, CommRing (R' i)]
  [∀ i, CommRing (R i)] {ψ : ∀ i, R' i →+* R i} {Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R' i)} {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i)}
  {β : ∀ (j : ℤ) (i : I), (Y' i).X j →ₛₗ[ψ i] (Y i).X j} (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i))
  (hd : ∀ j j', ∀ i ∈ G, ∀ v, β j' i (((Y' i).d j j').hom v) = ((Y i).d j j').hom (β j i v))
  {k : Type} [Field k] {x : (∀ i, R' i) →+* k} {𝔞 : Ideal (∀ i, R i)} (h𝔞 : ∀ a, x a = 0 → (fun i => ψ i (a i)) ∈ 𝔞)
  {h : ℕ}
include hβ hd h𝔞

theorem sPhi_d (s : ∀ j, (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (Fin h → ∀ i, R' i)) (j : ℤ)
    (hs : Small x (s (j + 1) ∘ₗ piD Y' j (j + 1))) :
    sPhi G ψ Y' Y hβ h s (j + 1) ∘ₗ piD Y j (j + 1) ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  unfold sPhi
  rw [LinearMap.comp_assoc, ← trans_comp_restr, ← trans_d hβ (hd j (j + 1)),
    ← trans_comp (hβ j) (hβ (j + 1))]
  refine smul_top_comp_left _ _ (trans_small (𝔪 := RingHom.ker x) _ _ (fun m hm => h𝔞 m (RingHom.mem_ker.1 hm)) ?_)
  rw [LinearMap.comp_assoc]
  exact smul_top_comp_left _ _ hs

theorem tPhi_d (t : ∀ j, (Fin h → ∀ i, R' i) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j)) (j : ℤ)
    (ht : Small x (piD Y' j (j + 1) ∘ₗ t j)) :
    piD Y j (j + 1) ∘ₗ tPhi (β := β) G ψ Y' Y h t j ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  unfold tPhi
  rw [← LinearMap.comp_assoc, ← restr_comp_trans (G := G) (fun i _ => isBaseChange_coordMap h ψ i) (β j)
    (t j ∘ₗ (cur h).symm.toLinearMap) (piD Y j (j + 1)), ← trans_d hβ (hd j (j + 1)),
    ← trans_comp (fun i _ => isBaseChange_coordMap h ψ i) (hβ j)]
  apply smul_top_comp_right
  apply trans_small (𝔪 := RingHom.ker x) (fun i _ => isBaseChange_coordMap h ψ i) (β (j + 1)) (fun m hm => h𝔞 m (RingHom.mem_ker.1 hm))
  rw [← LinearMap.comp_assoc]
  exact smul_top_comp_right _ ht _

end transport3

section blocks
variable {I : Type} [DecidableEq I] {G : Set I} [DecidablePred (· ∈ G)] {R' R : I → Type} [∀ i, CommRing (R' i)]
  [∀ i, CommRing (R i)] {ψ : ∀ i, R' i →+* R i} {h : ℕ}

def productBlock (R : I → Type) [∀ i, CommRing (R i)] (deg : Fin h → ℤ) (j : ℤ) : (∀ i, Fin h → R i) →ₗ[∀ i, R i] (∀ i, Fin h → R i) :=
  (cur h).toLinearMap ∘ₗ blk deg j ∘ₗ (cur h).symm.toLinearMap

theorem productBlock_apply (deg : Fin h → ℤ) (j : ℤ) (W : ∀ i, Fin h → R i) (i : I) (u : Fin h) :
    productBlock R deg j W i u = if deg u = j then W i u else 0 := by
  simp [productBlock, cur, blk, Matrix.mulVec_diagonal]; split_ifs <;> simp

theorem trans_productBlock (deg : Fin h → ℤ) (j : ℤ) :
    trans G ψ (fun i _ => isBaseChange_coordMap h ψ i) (coordMap h ψ) (productBlock R' deg j) = restr G (productBlock R deg j) := by
  refine trans_eq _ _ _ _ (fun i hi m => ?_) (fun i hi => ?_)
  · rw [stage_restr, if_pos hi]
    ext u
    simp only [stage, LinearMap.coe_mk, AddHom.coe_mk, productBlock_apply, Pi.single_eq_same, coordMap, apply_ite (ψ i), map_zero]
  · rw [stage_restr, if_neg hi]

theorem trans_id {M' M : I → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module (R' i) (M' i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module (R i) (M i)] {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) :
    trans G ψ hβ β LinearMap.id = restr G LinearMap.id := by
  refine trans_eq _ _ _ _ (fun i hi m => ?_) (fun i hi => ?_)
  · rw [stage_restr, if_pos hi]; simp [stage]
  · rw [stage_restr, if_neg hi]

theorem blk_eq (deg : Fin h → ℤ) (j : ℤ) :
    blk (A := ∀ i, R i) deg j = (cur h).symm.toLinearMap ∘ₗ productBlock R deg j ∘ₗ (cur h).toLinearMap := by
  ext v u : 2; simp [productBlock]

theorem productBlock_comp_cur (deg : Fin h → ℤ) (j : ℤ) :
    productBlock R deg j ∘ₗ (cur h).toLinearMap = (cur h).toLinearMap ∘ₗ blk (A := ∀ i, R i) deg j := by
  refine LinearMap.ext fun v => ?_; simp [productBlock]

theorem cur_symm_comp_productBlock (deg : Fin h → ℤ) (j : ℤ) :
    (cur h).symm.toLinearMap ∘ₗ productBlock R deg j = blk (A := ∀ i, R i) deg j ∘ₗ (cur h).symm.toLinearMap := by
  refine LinearMap.ext fun v => ?_; simp [productBlock]

theorem cur_comp_symm_comp {M : Type} [AddCommGroup M] [Module (∀ i, R i) M] (X : M →ₗ[∀ i, R i] (∀ i, Fin h → R i)) :
    (cur h).toLinearMap ∘ₗ ((cur h).symm.toLinearMap ∘ₗ X) = X := by
  refine LinearMap.ext fun v => ?_; simp

theorem cur_symm_comp_comp {M : Type} [AddCommGroup M] [Module (∀ i, R i) M] (X : M →ₗ[∀ i, R i] (Fin h → ∀ i, R i)) :
    (cur h).symm.toLinearMap ∘ₗ ((cur h).toLinearMap ∘ₗ X) = X := by
  refine LinearMap.ext fun v => ?_; simp

end blocks

section transport4
variable {I : Type} [DecidableEq I] {G : Set I} [DecidablePred (· ∈ G)] {R' R : I → Type} [∀ i, CommRing (R' i)]
  [∀ i, CommRing (R i)] {ψ : ∀ i, R' i →+* R i} {Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R' i)} {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i)}
  {β : ∀ (j : ℤ) (i : I), (Y' i).X j →ₛₗ[ψ i] (Y i).X j} (hβ : ∀ j, ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β j i)) {h : ℕ}
include hβ

theorem blk_sPhi (deg : Fin h → ℤ) (s : ∀ j, (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (Fin h → ∀ i, R' i))
    (hbs : ∀ j, blk deg j ∘ₗ s j = s j) (j : ℤ) : blk deg j ∘ₗ sPhi G ψ Y' Y hβ h s j = sPhi G ψ Y' Y hβ h s j := by
  unfold sPhi
  rw [blk_eq]
  simp only [LinearMap.comp_assoc, cur_comp_symm_comp]
  refine congrArg (LinearMap.comp _) ?_
  rw [← restr_comp_trans (G := G) (hβ j) (coordMap h ψ) ((cur h).toLinearMap ∘ₗ s j) (productBlock R deg j),
    ← trans_productBlock (ψ := ψ) deg j, ← trans_comp (hβ j) (fun i _ => isBaseChange_coordMap h ψ i), ← LinearMap.comp_assoc, productBlock_comp_cur,
    LinearMap.comp_assoc, hbs]

theorem tPhi_blk (deg : Fin h → ℤ) (t : ∀ j, (Fin h → ∀ i, R' i) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j))
    (hbt : ∀ j, t j ∘ₗ blk deg j = t j) (j : ℤ) : tPhi (β := β) G ψ Y' Y h t j ∘ₗ blk deg j = tPhi (β := β) G ψ Y' Y h t j := by
  unfold tPhi
  rw [blk_eq]
  simp only [LinearMap.comp_assoc, cur_comp_symm_comp]
  rw [← LinearMap.comp_assoc]
  refine congrArg (· ∘ₗ (cur (R := R) h).toLinearMap) ?_
  rw [← trans_comp_restr (G := G) (fun i _ => isBaseChange_coordMap h ψ i) (β j)
      (t j ∘ₗ (cur h).symm.toLinearMap) (productBlock R deg j), ← trans_productBlock (ψ := ψ) deg j,
    ← trans_comp (fun i _ => isBaseChange_coordMap h ψ i) (fun i _ => isBaseChange_coordMap h ψ i)]
  refine congrArg _ ?_
  rw [LinearMap.comp_assoc, cur_symm_comp_productBlock, ← LinearMap.comp_assoc, hbt]

variable {k : Type} [Field k] {x : (∀ i, R' i) →+* k} {𝔞 : Ideal (∀ i, R i)} (h𝔞 : ∀ a, x a = 0 → (fun i => ψ i (a i)) ∈ 𝔞)
  (h1 : ind G R - 1 ∈ 𝔞)
include h𝔞 h1

theorem sPhi_tPhi (deg : Fin h → ℤ) (c : ∀ i, R' i) (s : ∀ j, (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (Fin h → ∀ i, R' i))
    (t : ∀ j, (Fin h → ∀ i, R' i) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j)) (j : ℤ) (hst : Small x (s j ∘ₗ t j - c • blk deg j)) :
    sPhi G ψ Y' Y hβ h s j ∘ₗ tPhi (β := β) G ψ Y' Y h t j - (fun i => ψ i (c i)) • blk deg j ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  have e1 : sPhi G ψ Y' Y hβ h s j ∘ₗ tPhi (β := β) G ψ Y' Y h t j = (cur h).symm.toLinearMap ∘ₗ
      trans G ψ (fun i _ => isBaseChange_coordMap h ψ i) (coordMap h ψ) ((cur h).toLinearMap ∘ₗ (s j ∘ₗ t j) ∘ₗ (cur h).symm.toLinearMap)
        ∘ₗ (cur h).toLinearMap := by
    unfold sPhi tPhi
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (trans G ψ (fun i _ => isBaseChange_coordMap h ψ i) (β j) _),
      ← trans_comp (fun i _ => isBaseChange_coordMap h ψ i) (hβ j)]
    simp only [LinearMap.comp_assoc]
  have e2 : (cur h).toLinearMap ∘ₗ (s j ∘ₗ t j) ∘ₗ (cur h).symm.toLinearMap =
      (cur h).toLinearMap ∘ₗ (s j ∘ₗ t j - c • blk deg j) ∘ₗ (cur h).symm.toLinearMap + c • productBlock R' deg j := by
    refine LinearMap.ext fun v => ?_; simp [productBlock]
  rw [e1, e2, trans_add, trans_smul, trans_productBlock, blk_eq (R := R) deg j, LinearMap.add_comp, LinearMap.comp_add, add_sub_assoc]
  apply Submodule.add_mem
  · apply smul_top_comp_left; apply smul_top_comp_right
    apply trans_small (𝔪 := RingHom.ker x) (fun i _ => isBaseChange_coordMap h ψ i) (coordMap h ψ) (fun m hm => h𝔞 m (RingHom.mem_ker.1 hm))
    apply smul_top_comp_left; apply smul_top_comp_right; exact hst
  have e4 : (cur h).symm.toLinearMap ∘ₗ (((fun i => ψ i (c i)) • restr G (productBlock R deg j)) ∘ₗ (cur h).toLinearMap) -
      (fun i => ψ i (c i)) • ((cur h).symm.toLinearMap ∘ₗ productBlock R deg j ∘ₗ (cur h).toLinearMap) =
      (fun i => ψ i (c i)) • ((cur h).symm.toLinearMap ∘ₗ (restr G (productBlock R deg j) - productBlock R deg j) ∘ₗ (cur h).toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_sub, smul_sub]
  rw [e4]
  apply Submodule.smul_mem; apply smul_top_comp_left; apply smul_top_comp_right; exact restr_sub_mem h1 (productBlock R deg j)

theorem tPhi_sPhi (hd : ∀ j j', ∀ i ∈ G, ∀ v, β j' i (((Y' i).d j j').hom v) = ((Y i).d j j').hom (β j i v))
    (s : ∀ j, (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (Fin h → ∀ i, R' i))
    (t : ∀ j, (Fin h → ∀ i, R' i) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j)) (j : ℤ) (e : ∀ i, R' i)
    (a : (∀ i, (Y' i).X j) →ₗ[∀ i, R' i] (∀ i, (Y' i).X (j - 1))) (b : (∀ i, (Y' i).X (j + 1)) →ₗ[∀ i, R' i] (∀ i, (Y' i).X j))
    (hts : Small x (t j ∘ₗ s j - e • LinearMap.id - piD Y' (j - 1) j ∘ₗ a - b ∘ₗ piD Y' j (j + 1))) :
    tPhi (β := β) G ψ Y' Y h t j ∘ₗ sPhi G ψ Y' Y hβ h s j - (fun i => ψ i (e i)) • LinearMap.id -
      piD Y (j - 1) j ∘ₗ trans G ψ (hβ j) (β (j - 1)) a - trans G ψ (hβ (j + 1)) (β j) b ∘ₗ piD Y j (j + 1)
      ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  have e1 : tPhi (β := β) G ψ Y' Y h t j ∘ₗ sPhi G ψ Y' Y hβ h s j = trans G ψ (hβ j) (β j) (t j ∘ₗ s j) := by
    unfold tPhi sPhi
    simp only [LinearMap.comp_assoc, cur_comp_symm_comp]
    rw [← trans_comp (hβ j) (fun i _ => isBaseChange_coordMap h ψ i)]
    exact congrArg _ (by rw [LinearMap.comp_assoc, cur_symm_comp_comp])
  have e2 : piD Y (j - 1) j ∘ₗ trans G ψ (hβ j) (β (j - 1)) a = trans G ψ (hβ j) (β j) (piD Y' (j - 1) j ∘ₗ a) := by
    rw [← restr_comp_trans (G := G) (hβ j) (β (j - 1)) a (piD Y (j - 1) j), ← trans_d hβ (hd (j - 1) j),
      ← trans_comp (hβ j) (hβ (j - 1))]
  have e3 : trans G ψ (hβ (j + 1)) (β j) b ∘ₗ piD Y j (j + 1) = trans G ψ (hβ j) (β j) (b ∘ₗ piD Y' j (j + 1)) := by
    rw [← trans_comp_restr (G := G) (hβ (j + 1)) (β j) b (piD Y j (j + 1)), ← trans_d hβ (hd j (j + 1)),
      ← trans_comp (hβ j) (hβ (j + 1))]
  have e4 : tPhi (β := β) G ψ Y' Y h t j ∘ₗ sPhi G ψ Y' Y hβ h s j - (fun i => ψ i (e i)) • LinearMap.id -
      piD Y (j - 1) j ∘ₗ trans G ψ (hβ j) (β (j - 1)) a - trans G ψ (hβ (j + 1)) (β j) b ∘ₗ piD Y j (j + 1) =
      trans G ψ (hβ j) (β j) (t j ∘ₗ s j - e • LinearMap.id - piD Y' (j - 1) j ∘ₗ a - b ∘ₗ piD Y' j (j + 1)) +
      (fun i => ψ i (e i)) • (restr G LinearMap.id - LinearMap.id) := by
    rw [e1, e2, e3, trans_sub, trans_sub, trans_sub, trans_smul, trans_id (hβ j)]
    rw [smul_sub]; abel
  rw [e4]
  exact Submodule.add_mem _ (trans_small (𝔪 := RingHom.ker x) _ _ (fun m hm => h𝔞 m (RingHom.mem_ker.1 hm)) hts)
    (Submodule.smul_mem _ _ (restr_sub_mem h1 _))

end transport4

end ArtinAllFieldsProofs.StageRingChange
