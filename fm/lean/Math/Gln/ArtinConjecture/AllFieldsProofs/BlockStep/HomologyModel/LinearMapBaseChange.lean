import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.RankFactorisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange

section stage
variable {R' R : Type} [CommRing R'] [CommRing R] {ψ : R' →+* R} {M' N' P' M N P : Type}
  [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N'] [AddCommGroup P'] [Module R' P']
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem exists_bcMap {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g : M' →ₗ[R'] N') :
    ∃ G : M →ₗ[R] N, ∀ v, G (β v) = γ (g v) := by
  obtain ⟨ι, b, b', hb⟩ := hβ
  refine ⟨b'.constr R fun k => γ (g (b k)), fun v => ?_⟩
  have : ((b'.constr R fun k => γ (g (b k))).comp β : M' →ₛₗ[ψ] N) = (γ.comp g : M' →ₛₗ[ψ] N) :=
    b.ext fun k => by simp [hb k, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this v

theorem eq_of_isBaseChange_of_apply_eq {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) {G G' : M →ₗ[R] N} (h : ∀ v, G (β v) = G' (β v)) : G = G' := by
  obtain ⟨ι, b, b', hb⟩ := hβ
  exact b'.ext fun k => by rw [← hb k]; exact h _

def bcMap {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g : M' →ₗ[R'] N') : M →ₗ[R] N :=
  (exists_bcMap hβ γ g).choose

theorem bcMap_spec {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g : M' →ₗ[R'] N') (v : M') :
    bcMap hβ γ g (β v) = γ (g v) := (exists_bcMap hβ γ g).choose_spec v

theorem bcMap_eq {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g : M' →ₗ[R'] N') {G : M →ₗ[R] N}
    (h : ∀ v, G (β v) = γ (g v)) : bcMap hβ γ g = G :=
  eq_of_isBaseChange_of_apply_eq hβ fun v => (bcMap_spec hβ γ g v).trans (h v).symm

theorem bcMap_comp {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) {γ : N' →ₛₗ[ψ] N} (hγ : ArtinAllFields.EF.Sh.IsBC γ) (ε : P' →ₛₗ[ψ] P)
    (g : M' →ₗ[R'] N') (g' : N' →ₗ[R'] P') : bcMap hβ ε (g' ∘ₗ g) = bcMap hγ ε g' ∘ₗ bcMap hβ γ g :=
  bcMap_eq hβ ε _ fun v => by simp [bcMap_spec]

theorem bcMap_add {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g g' : M' →ₗ[R'] N') :
    bcMap hβ γ (g + g') = bcMap hβ γ g + bcMap hβ γ g' :=
  bcMap_eq hβ γ _ fun v => by simp [bcMap_spec]

theorem bcMap_sub {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (g g' : M' →ₗ[R'] N') :
    bcMap hβ γ (g - g') = bcMap hβ γ g - bcMap hβ γ g' :=
  bcMap_eq hβ γ _ fun v => by simp [bcMap_spec]

theorem bcMap_smul {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) (γ : N' →ₛₗ[ψ] N) (r : R') (g : M' →ₗ[R'] N') :
    bcMap hβ γ (r • g) = ψ r • bcMap hβ γ g :=
  bcMap_eq hβ γ _ fun v => by simp [bcMap_spec]

theorem bcMap_id {β : M' →ₛₗ[ψ] M} (hβ : ArtinAllFields.EF.Sh.IsBC β) : bcMap hβ β LinearMap.id = LinearMap.id :=
  bcMap_eq hβ β _ fun v => rfl

end stage

section prod
variable {I : Type} [DecidableEq I] {R' R : I → Type} [∀ i, CommRing (R' i)] [∀ i, CommRing (R i)]
  {M' N' P' M N P : I → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module (R' i) (M' i)] [∀ i, AddCommGroup (N' i)]
  [∀ i, Module (R' i) (N' i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module (R' i) (P' i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Module (R i) (P i)]

def stage (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (i : I) : M' i →ₗ[R' i] N' i where
  toFun m := F (Pi.single i m) i
  map_add' m m' := by rw [Pi.single_add, map_add]; rfl
  map_smul' c m := by
    have : (Pi.single i (c • m) : ∀ j, M' j) = (Pi.single i c : ∀ j, R' j) • Pi.single i m := by
      ext j; by_cases e : j = i
      · subst e; simp
      · simp [Pi.single_eq_of_ne e]
    rw [this, map_smul]; simp

theorem stage_apply (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (v : ∀ i, M' i) (i : I) : F v i = stage F i (v i) := by
  have e : (Pi.single i (1 : R' i) : ∀ j, R' j) • v = Pi.single i (v i) := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have := congrFun (F.map_smul (Pi.single i (1 : R' i) : ∀ j, R' j) v) i
  rw [e] at this
  rw [show stage F i (v i) = F (Pi.single i (v i)) i from rfl, this]
  simp

theorem stage_comp (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (F' : (∀ i, N' i) →ₗ[∀ i, R' i] (∀ i, P' i)) (i : I) :
    stage (F' ∘ₗ F) i = stage F' i ∘ₗ stage F i := by
  ext m; simp only [stage, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]; rw [stage_apply F']; rfl

theorem stage_add (F F' : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (i : I) : stage (F + F') i = stage F i + stage F' i := rfl
theorem stage_sub (F F' : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (i : I) : stage (F - F') i = stage F i - stage F' i := rfl
theorem stage_smul (r : ∀ i, R' i) (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (i : I) : stage (r • F) i = r i • stage F i := rfl

variable (G : Set I) [DecidablePred (· ∈ G)] (ψ : ∀ i, R' i →+* R i)

def trans {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i) where
  toFun v i := if hi : i ∈ G then bcMap (hβ i hi) (γ i) (stage F i) (v i) else 0
  map_add' v v' := by ext i; by_cases hi : i ∈ G <;> simp [hi]
  map_smul' r v := by ext i; by_cases hi : i ∈ G <;> simp [hi]

variable {G ψ}

theorem trans_apply {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (v : ∀ i, M i) (i : I) (hi : i ∈ G) :
    trans G ψ hβ γ F v i = bcMap (hβ i hi) (γ i) (stage F i) (v i) := by simp [trans, hi]

theorem trans_out {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (v : ∀ i, M i) (i : I) (hi : i ∉ G) : trans G ψ hβ γ F v i = 0 := by
  simp [trans, hi]

theorem trans_comp {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) {γ : ∀ i, N' i →ₛₗ[ψ i] N i}
    (hγ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (γ i)) (ε : ∀ i, P' i →ₛₗ[ψ i] P i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (F' : (∀ i, N' i) →ₗ[∀ i, R' i] (∀ i, P' i)) :
    trans G ψ hβ ε (F' ∘ₗ F) = trans G ψ hγ ε F' ∘ₗ trans G ψ hβ γ F := by
  ext v i
  by_cases hi : i ∈ G
  · simp only [LinearMap.comp_apply, trans_apply _ _ _ _ _ hi, stage_comp, bcMap_comp (hβ i hi) (hγ i hi)]
  · simp only [LinearMap.comp_apply, trans_out _ _ _ _ _ hi]

theorem trans_add {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F F' : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) : trans G ψ hβ γ (F + F') = trans G ψ hβ γ F + trans G ψ hβ γ F' := by
  ext v i
  by_cases hi : i ∈ G
  · simp only [LinearMap.add_apply, Pi.add_apply, trans_apply _ _ _ _ _ hi, stage_add, bcMap_add]
  · simp only [LinearMap.add_apply, Pi.add_apply, trans_out _ _ _ _ _ hi, add_zero]

theorem trans_sub {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F F' : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) : trans G ψ hβ γ (F - F') = trans G ψ hβ γ F - trans G ψ hβ γ F' := by
  ext v i
  by_cases hi : i ∈ G
  · simp only [LinearMap.sub_apply, Pi.sub_apply, trans_apply _ _ _ _ _ hi, stage_sub, bcMap_sub]
  · simp only [LinearMap.sub_apply, Pi.sub_apply, trans_out _ _ _ _ _ hi, sub_zero]

theorem trans_smul {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (r : ∀ i, R' i) (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) :
    trans G ψ hβ γ (r • F) = (fun i => ψ i (r i)) • trans G ψ hβ γ F := by
  ext v i
  by_cases hi : i ∈ G
  · show _ = ψ i (r i) • trans G ψ hβ γ F v i
    rw [trans_apply _ _ _ _ _ hi, trans_apply _ _ _ _ _ hi, stage_smul, bcMap_smul]; rfl
  · show _ = ψ i (r i) • trans G ψ hβ γ F v i
    rw [trans_out _ _ _ _ _ hi, trans_out _ _ _ _ _ hi, smul_zero]

theorem trans_small {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    {𝔪 : Ideal (∀ i, R' i)} {𝔞 : Ideal (∀ i, R i)} (h𝔪 : ∀ m ∈ 𝔪, (fun i => ψ i (m i)) ∈ 𝔞)
    {F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)} (hF : F ∈ 𝔪 • (⊤ : Submodule (∀ i, R' i) _)) :
    trans G ψ hβ γ F ∈ 𝔞 • (⊤ : Submodule (∀ i, R i) _) := by
  refine Submodule.smul_induction_on hF (fun m hm g _ => ?_) (fun g g' h h' => ?_)
  · rw [trans_smul]; exact Submodule.smul_mem_smul (h𝔪 m hm) Submodule.mem_top
  · rw [trans_add]; exact Submodule.add_mem _ h h'

end prod

section free
variable {I : Type} {R : I → Type} [∀ i, CommRing (R i)] (h : ℕ)

def cur : (Fin h → ∀ i, R i) ≃ₗ[∀ i, R i] (∀ i, Fin h → R i) where
  toFun v i u := v u i
  invFun w u i := w i u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {R' : I → Type} [∀ i, CommRing (R' i)] (ψ : ∀ i, R' i →+* R i)

def coordMap (i : I) : (Fin h → R' i) →ₛₗ[ψ i] (Fin h → R i) where
  toFun v u := ψ i (v u)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem isBaseChange_coordMap (i : I) : ArtinAllFields.EF.Sh.IsBC (coordMap h ψ i) :=
  ⟨Fin h, Pi.basisFun (R' i) (Fin h), Pi.basisFun (R i) (Fin h), fun k => by
    ext u; simp [coordMap, Pi.basisFun_apply, Pi.single_apply, apply_ite (ψ i)]⟩

end free

section more
variable {I : Type} [DecidableEq I] {R' R : I → Type} [∀ i, CommRing (R' i)] [∀ i, CommRing (R i)]
  {M' N' M N : I → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module (R' i) (M' i)] [∀ i, AddCommGroup (N' i)]
  [∀ i, Module (R' i) (N' i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]
  {G : Set I} [DecidablePred (· ∈ G)] {ψ : ∀ i, R' i →+* R i}

theorem trans_eq {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) (Φ : (∀ i, M i) →ₗ[∀ i, R i] (∀ i, N i))
    (good : ∀ i ∈ G, ∀ m, stage Φ i (β i m) = γ i (stage F i m)) (bad : ∀ i ∉ G, stage Φ i = 0) : trans G ψ hβ γ F = Φ := by
  ext v i
  by_cases hi : i ∈ G
  · rw [trans_apply _ _ _ _ _ hi, stage_apply Φ, bcMap_eq (hβ i hi) (γ i) (stage F i) (good i hi)]
  · rw [trans_out _ _ _ _ _ hi, stage_apply Φ, bad i hi, LinearMap.zero_apply]

theorem trans_apply_eq {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) {v w : ∀ i, M i} (h : ∀ i ∈ G, v i = w i) :
    trans G ψ hβ γ F v = trans G ψ hβ γ F w := by
  ext i
  by_cases hi : i ∈ G
  · rw [trans_apply _ _ _ _ _ hi, trans_apply _ _ _ _ _ hi, h i hi]
  · rw [trans_out _ _ _ _ _ hi, trans_out _ _ _ _ _ hi]

theorem trans_stage_good {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) {i : I} (hi : i ∈ G) (m : M' i) :
    stage (trans G ψ hβ γ F) i (β i m) = γ i (stage F i m) := by
  rw [stage, LinearMap.coe_mk, AddHom.coe_mk, trans_apply _ _ _ _ _ hi, Pi.single_eq_same, bcMap_spec]

theorem trans_stage_bad {β : ∀ i, M' i →ₛₗ[ψ i] M i} (hβ : ∀ i ∈ G, ArtinAllFields.EF.Sh.IsBC (β i)) (γ : ∀ i, N' i →ₛₗ[ψ i] N i)
    (F : (∀ i, M' i) →ₗ[∀ i, R' i] (∀ i, N' i)) {i : I} (hi : i ∉ G) : stage (trans G ψ hβ γ F) i = 0 := by
  ext m; rw [stage, LinearMap.coe_mk, AddHom.coe_mk, trans_out _ _ _ _ _ hi, LinearMap.zero_apply]

end more

section ideal
variable {A : Type} [CommRing A] (𝔞 : Ideal A) {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

theorem smul_top_comp_left (g : N →ₗ[A] P) {f : M →ₗ[A] N} (hf : f ∈ 𝔞 • (⊤ : Submodule A (M →ₗ[A] N))) :
    g ∘ₗ f ∈ 𝔞 • (⊤ : Submodule A (M →ₗ[A] P)) := by
  refine Submodule.smul_induction_on hf (fun m hm f' _ => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
  · rw [LinearMap.comp_smul]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [LinearMap.comp_add]; exact Submodule.add_mem _ h₁ h₂

theorem smul_top_comp_right {g : N →ₗ[A] P} (hg : g ∈ 𝔞 • (⊤ : Submodule A (N →ₗ[A] P))) (f : M →ₗ[A] N) :
    g ∘ₗ f ∈ 𝔞 • (⊤ : Submodule A (M →ₗ[A] P)) := by
  refine Submodule.smul_induction_on hg (fun m hm g' _ => ?_) (fun g₁ g₂ h₁ h₂ => ?_)
  · rw [LinearMap.smul_comp]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [LinearMap.add_comp]; exact Submodule.add_mem _ h₁ h₂

end ideal

end ArtinAllFieldsProofs.StageRingChange
