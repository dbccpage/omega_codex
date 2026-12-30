import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange.FaithfulCore
open ArtinAllFields ArtinAllFields.EF.BlockStep₂ CategoryTheory

variable {A : Type} [CommRing A] (𝔟 : Ideal A)

theorem map_mem {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (L : M →ₗ[A] N) {x : M}
    (hx : x ∈ 𝔟 • (⊤ : Submodule A M)) : L x ∈ 𝔟 • (⊤ : Submodule A N) := by
  have h : L x ∈ (𝔟 • (⊤ : Submodule A M)).map L := Submodule.mem_map_of_mem hx
  rw [Submodule.map_smul''] at h
  exact (Submodule.smul_le.2 fun r hr n _ => Submodule.smul_mem_smul hr Submodule.mem_top) h

variable {P Q R : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [AddCommGroup R] [Module A R]

theorem comp_left {u : P →ₗ[A] Q} (g : Q →ₗ[A] R) (hu : u ∈ 𝔟 • (⊤ : Submodule A (P →ₗ[A] Q))) :
    g ∘ₗ u ∈ 𝔟 • (⊤ : Submodule A (P →ₗ[A] R)) :=
  map_mem 𝔟 ({ toFun := fun u => g ∘ₗ u, map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp } :
    (P →ₗ[A] Q) →ₗ[A] (P →ₗ[A] R)) hu

theorem comp_right {u : Q →ₗ[A] R} (g : P →ₗ[A] Q) (hu : u ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] R))) :
    u ∘ₗ g ∈ 𝔟 • (⊤ : Submodule A (P →ₗ[A] R)) :=
  map_mem 𝔟 ({ toFun := fun u => u ∘ₗ g, map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp } :
    (Q →ₗ[A] R) →ₗ[A] (P →ₗ[A] R)) hu

theorem of_smul {M : Type} [AddCommGroup M] [Module A M] {ε : A} (hε : IsUnit ε) {x : M}
    (h : ε • x ∈ 𝔟 • (⊤ : Submodule A M)) : x ∈ 𝔟 • (⊤ : Submodule A M) := by
  obtain ⟨u, rfl⟩ := hε
  simpa [smul_smul] using Submodule.smul_mem _ ((u⁻¹ : Aˣ) : A) h

variable {Y₀ Y₁ Y₂ : Type} [AddCommGroup Y₀] [Module A Y₀] [AddCommGroup Y₁] [Module A Y₁] [AddCommGroup Y₂] [Module A Y₂]

theorem null_of (d₀ : Y₀ →ₗ[A] Y₁) (d₁ : Y₁ →ₗ[A] Y₂) (s : Y₁ →ₗ[A] Q) (t : Q →ₗ[A] Y₁) (x₀ : Y₀ →ₗ[A] Y₀) (x : Y₁ →ₗ[A] Y₁)
    (x₂ : Y₂ →ₗ[A] Y₂) (hx₀ : x ∘ₗ d₀ = d₀ ∘ₗ x₀) (hx₂ : d₁ ∘ₗ x = x₂ ∘ₗ d₁)
    (hsd : s ∘ₗ d₀ ∈ 𝔟 • (⊤ : Submodule A (Y₀ →ₗ[A] Q))) {ε : A} (hε : IsUnit ε) (a : Y₁ →ₗ[A] Y₀) (b : Y₂ →ₗ[A] Y₁)
    (hts : t ∘ₗ s - ε • LinearMap.id - d₀ ∘ₗ a - b ∘ₗ d₁ ∈ 𝔟 • (⊤ : Submodule A (Y₁ →ₗ[A] Y₁)))
    (hsxt : s ∘ₗ x ∘ₗ t ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q))) :
    ∃ (a' : Y₁ →ₗ[A] Y₀) (b' : Y₂ →ₗ[A] Y₁), x - d₀ ∘ₗ a' - b' ∘ₗ d₁ ∈ 𝔟 • (⊤ : Submodule A (Y₁ →ₗ[A] Y₁)) := by
  obtain ⟨u, rfl⟩ := hε
  have e0 : ∀ w, x (d₀ w) = d₀ (x₀ w) := fun w => LinearMap.congr_fun hx₀ w
  have e2 : ∀ w, d₁ (x w) = x₂ (d₁ w) := fun w => LinearMap.congr_fun hx₂ w
  set H := t ∘ₗ s - (u : A) • LinearMap.id - d₀ ∘ₗ a - b ∘ₗ d₁ with hH
  have key : ((u : A) * u) • x - d₀ ∘ₗ (-((u : A) • (a ∘ₗ x))) - (-(t ∘ₗ s ∘ₗ x ∘ₗ b + (u : A) • (b ∘ₗ x₂))) ∘ₗ d₁ =
      t ∘ₗ (s ∘ₗ x ∘ₗ t) ∘ₗ s - t ∘ₗ (s ∘ₗ d₀) ∘ₗ x₀ ∘ₗ a - (t ∘ₗ s ∘ₗ x) ∘ₗ H - (u : A) • (H ∘ₗ x) := by
    ext v
    simp only [hH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_sub, map_smul, map_neg, e0, e2]
    module
  have mem : t ∘ₗ (s ∘ₗ x ∘ₗ t) ∘ₗ s - t ∘ₗ (s ∘ₗ d₀) ∘ₗ x₀ ∘ₗ a - (t ∘ₗ s ∘ₗ x) ∘ₗ H - (u : A) • (H ∘ₗ x) ∈
      𝔟 • (⊤ : Submodule A (Y₁ →ₗ[A] Y₁)) :=
    sub_mem (sub_mem (sub_mem (comp_left 𝔟 t (comp_right 𝔟 s hsxt))
      (comp_left 𝔟 t (comp_right 𝔟 (x₀ ∘ₗ a) hsd))) (comp_left 𝔟 _ hts))
      (Submodule.smul_mem _ _ (comp_right 𝔟 x hts))
  set c : A := ((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) with hc
  refine ⟨c • -((u : A) • (a ∘ₗ x)), c • -(t ∘ₗ s ∘ₗ x ∘ₗ b + (u : A) • (b ∘ₗ x₂)), of_smul 𝔟 (u.isUnit.mul u.isUnit) ?_⟩
  have e : ((u : A) * u) • (x - d₀ ∘ₗ (c • -((u : A) • (a ∘ₗ x))) - (c • -(t ∘ₗ s ∘ₗ x ∘ₗ b + (u : A) • (b ∘ₗ x₂))) ∘ₗ d₁) =
      ((u : A) * u) • x - d₀ ∘ₗ (-((u : A) • (a ∘ₗ x))) - (-(t ∘ₗ s ∘ₗ x ∘ₗ b + (u : A) • (b ∘ₗ x₂))) ∘ₗ d₁ := by
    have h1 : ((u : A) * u) * c = 1 := by
      rw [hc, mul_mul_mul_comm, Units.mul_inv, one_mul]
    rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, smul_sub, smul_smul, smul_smul, h1, one_smul, one_smul]
  rw [e, key]
  exact mem

section words
variable {ι : Type} (d₀ : Y₀ →ₗ[A] Y₁) (d₁ : Y₁ →ₗ[A] Y₂) (s : Y₁ →ₗ[A] Q) (t : Q →ₗ[A] Y₁) (B : Q →ₗ[A] Q)
  (z₀ : ι → Module.End A Y₀) (z : ι → Module.End A Y₁) (z₂ : ι → Module.End A Y₂) (m : ι → Module.End A Q)

theorem prod_comm₀ (h : ∀ ν, z ν ∘ₗ d₀ = d₀ ∘ₗ z₀ ν) (w : List ι) : (w.map z).prod ∘ₗ d₀ = d₀ ∘ₗ (w.map z₀).prod := by
  induction w with
  | nil => rfl
  | cons ν w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc]

theorem prod_comm₂ (h : ∀ ν, d₁ ∘ₗ z ν = z₂ ν ∘ₗ d₁) (w : List ι) : d₁ ∘ₗ (w.map z).prod = (w.map z₂).prod ∘ₗ d₁ := by
  induction w with
  | nil => rfl
  | cons ν w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

theorem evp_comp_eq_comp_evp (h : ∀ ν, z ν ∘ₗ d₀ = d₀ ∘ₗ z₀ ν) (P : List ι →₀ A) : evalWords id z P ∘ₗ d₀ = d₀ ∘ₗ evalWords id z₀ P := by
  induction P using Finsupp.induction_linear with
  | zero => simp [evalWords]
  | add P P' h h' =>
    rw [evalWords, evalWords, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), LinearMap.add_comp, LinearMap.comp_add]
    exact congrArg₂ _ h h'
  | single w c =>
    simp only [evalWords, Finsupp.sum_single_index, zero_smul, id, LinearMap.smul_comp, LinearMap.comp_smul, prod_comm₀ d₀ z₀ z h]

theorem comp_evp_eq_evp_comp (h : ∀ ν, d₁ ∘ₗ z ν = z₂ ν ∘ₗ d₁) (P : List ι →₀ A) : d₁ ∘ₗ evalWords id z P = evalWords id z₂ P ∘ₗ d₁ := by
  induction P using Finsupp.induction_linear with
  | zero => simp [evalWords]
  | add P P' h h' =>
    rw [evalWords, evalWords, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), LinearMap.add_comp, LinearMap.comp_add]
    exact congrArg₂ _ h h'
  | single w c =>
    simp only [evalWords, Finsupp.sum_single_index, zero_smul, id, LinearMap.smul_comp, LinearMap.comp_smul, prod_comm₂ d₁ z z₂ h]

variable {d₀ d₁ s t B z₀ z z₂ m} {γ ε : A} (hs : B ∘ₗ s = s) (hsd : s ∘ₗ d₀ ∈ 𝔟 • (⊤ : Submodule A (Y₀ →ₗ[A] Q)))
  (hdt : d₁ ∘ₗ t ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Y₂))) (hγ : IsUnit γ) (hε : IsUnit ε) {a : Y₁ →ₗ[A] Y₀} {b : Y₂ →ₗ[A] Y₁}
  (hts : t ∘ₗ s - ε • LinearMap.id - d₀ ∘ₗ a - b ∘ₗ d₁ ∈ 𝔟 • (⊤ : Submodule A (Y₁ →ₗ[A] Y₁)))
  (hst : s ∘ₗ t - γ • B ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)))
  (hz₀ : ∀ ν, z ν ∘ₗ d₀ = d₀ ∘ₗ z₀ ν) (hz₂ : ∀ ν, d₁ ∘ₗ z ν = z₂ ν ∘ₗ d₁)
  (hZ : ∀ ν, s ∘ₗ z ν ∘ₗ t - γ • (m ν ∘ₗ B) ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)))
include hs hsd hdt hγ hε hts hst

theorem sub_smul_blk : (γ - ε) • B ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)) := by
  set H := t ∘ₗ s - ε • LinearMap.id - d₀ ∘ₗ a - b ∘ₗ d₁ with hH
  have hB : ∀ v, B (s v) = s v := fun v => LinearMap.congr_fun hs v
  have m1 : (s ∘ₗ t) ∘ₗ (s ∘ₗ t) - ε • (s ∘ₗ t) ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)) := by
    have e : (s ∘ₗ t) ∘ₗ (s ∘ₗ t) - ε • (s ∘ₗ t) = (s ∘ₗ d₀) ∘ₗ a ∘ₗ t + s ∘ₗ b ∘ₗ (d₁ ∘ₗ t) + s ∘ₗ H ∘ₗ t := by
      ext v
      simp only [hH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_sub, map_smul]
      abel
    rw [e]
    exact add_mem (add_mem (comp_right 𝔟 _ hsd) (comp_left 𝔟 s (comp_left 𝔟 b hdt))) (comp_left 𝔟 s (comp_right 𝔟 t hts))
  have m2 : (s ∘ₗ t) ∘ₗ (s ∘ₗ t) - γ • (s ∘ₗ t) ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)) := by
    have e : (s ∘ₗ t) ∘ₗ (s ∘ₗ t) - γ • (s ∘ₗ t) = (s ∘ₗ t - γ • B) ∘ₗ (s ∘ₗ t) := by
      ext v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hB]
    rw [e]
    exact comp_right 𝔟 _ hst
  apply of_smul 𝔟 hγ
  have e : γ • (γ - ε) • B = ((s ∘ₗ t) ∘ₗ (s ∘ₗ t) - ε • (s ∘ₗ t)) - ((s ∘ₗ t) ∘ₗ (s ∘ₗ t) - γ • (s ∘ₗ t)) +
      (ε • (s ∘ₗ t - γ • B) - γ • (s ∘ₗ t - γ • B)) := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply]
    module
  rw [e]
  exact add_mem (sub_mem m1 m2) (sub_mem (Submodule.smul_mem _ _ hst) (Submodule.smul_mem _ _ hst))

include hz₀ hz₂ hZ in
theorem word (w : List ι) : s ∘ₗ (w.map z).prod ∘ₗ t - γ • ((w.map m).prod ∘ₗ B) ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)) := by
  have hB : ∀ v, B (s v) = s v := fun v => LinearMap.congr_fun hs v
  have hγε := sub_smul_blk 𝔟 hs hsd hdt hγ hε hts hst
  induction w with
  | nil => simpa only [List.map_nil, List.prod_nil, Module.End.one_eq_id, LinearMap.id_comp] using hst
  | cons ν w ih =>
    set H := t ∘ₗ s - ε • LinearMap.id - d₀ ∘ₗ a - b ∘ₗ d₁ with hH
    set z' := (w.map z).prod
    set W := (w.map m).prod
    have e0 : ∀ v, z ν (d₀ v) = d₀ (z₀ ν v) := fun v => LinearMap.congr_fun (hz₀ ν) v
    have e2 : ∀ v, d₁ (z' v) = (w.map z₂).prod (d₁ v) := fun v => LinearMap.congr_fun (prod_comm₂ d₁ z z₂ hz₂ w) v
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply of_smul 𝔟 hε
    have e : ε • (s ∘ₗ (z ν ∘ₗ z') ∘ₗ t - γ • ((m ν ∘ₗ W) ∘ₗ B)) =
        ((s ∘ₗ z ν ∘ₗ t - γ • (m ν ∘ₗ B)) ∘ₗ (s ∘ₗ z' ∘ₗ t) + γ • (m ν ∘ₗ (s ∘ₗ z' ∘ₗ t - γ • (W ∘ₗ B))) +
          γ • ((m ν ∘ₗ W) ∘ₗ ((γ - ε) • B))) -
        ((s ∘ₗ d₀) ∘ₗ z₀ ν ∘ₗ a ∘ₗ z' ∘ₗ t + (s ∘ₗ z ν ∘ₗ b ∘ₗ (w.map z₂).prod) ∘ₗ (d₁ ∘ₗ t) + s ∘ₗ z ν ∘ₗ H ∘ₗ z' ∘ₗ t) := by
      ext v
      simp only [hH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_sub, map_smul, hB, e0, e2]
      module
    rw [e]
    refine sub_mem (add_mem (add_mem (comp_right 𝔟 _ (hZ ν)) (Submodule.smul_mem _ _ (comp_left 𝔟 _ ih)))
      (Submodule.smul_mem _ _ (comp_left 𝔟 _ hγε))) (add_mem (add_mem ?_ ?_) ?_)
    · exact comp_right 𝔟 _ hsd
    · exact comp_left 𝔟 _ hdt
    · exact comp_left 𝔟 s (comp_left 𝔟 _ (comp_right 𝔟 _ hts))

include hz₀ hz₂ hZ in
theorem comp_evp_comp_sub_smul_mem (P : List ι →₀ A) : s ∘ₗ evalWords id z P ∘ₗ t - γ • (evalWords id m P ∘ₗ B) ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q)) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [evalWords]
  | add P P' h h' =>
    have e : evalWords id z (P + P') = evalWords id z P + evalWords id z P' := by
      rw [evalWords, evalWords, evalWords, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])]
    have e' : evalWords id m (P + P') = evalWords id m P + evalWords id m P' := by
      rw [evalWords, evalWords, evalWords, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])]
    have e'' : s ∘ₗ evalWords id z (P + P') ∘ₗ t - γ • (evalWords id m (P + P') ∘ₗ B) =
        (s ∘ₗ evalWords id z P ∘ₗ t - γ • (evalWords id m P ∘ₗ B)) + (s ∘ₗ evalWords id z P' ∘ₗ t - γ • (evalWords id m P' ∘ₗ B)) := by
      rw [e, e', LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_comp, smul_add]
      abel
    rw [e'']
    exact add_mem h h'
  | single w c =>
    have e : s ∘ₗ evalWords id z (Finsupp.single w c) ∘ₗ t - γ • (evalWords id m (Finsupp.single w c) ∘ₗ B) =
        c • (s ∘ₗ (w.map z).prod ∘ₗ t - γ • ((w.map m).prod ∘ₗ B)) := by
      simp only [evalWords, Finsupp.sum_single_index, zero_smul, id, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub, smul_comm c γ]
    rw [e]
    exact Submodule.smul_mem _ _ (word 𝔟 hs hsd hdt hγ hε hts hst hz₀ hz₂ hZ w)

include hz₀ hz₂ hZ in
theorem evp_nullHomotopic_mod_ideal (P : List ι →₀ A) (hP : evalWords id m P ∘ₗ B ∈ 𝔟 • (⊤ : Submodule A (Q →ₗ[A] Q))) :
    ∃ (a' : Y₁ →ₗ[A] Y₀) (b' : Y₂ →ₗ[A] Y₁), evalWords id z P - d₀ ∘ₗ a' - b' ∘ₗ d₁ ∈ 𝔟 • (⊤ : Submodule A (Y₁ →ₗ[A] Y₁)) := by
  refine null_of 𝔟 d₀ d₁ s t (evalWords id z₀ P) (evalWords id z P) (evalWords id z₂ P) (evp_comp_eq_comp_evp d₀ z₀ z hz₀ P) (comp_evp_eq_evp_comp d₁ z z₂ hz₂ P) hsd hε a b hts ?_
  have h := comp_evp_comp_sub_smul_mem 𝔟 hs hsd hdt hγ hε hts hst hz₀ hz₂ hZ P
  simpa using add_mem h (Submodule.smul_mem _ γ hP)

end words

end ArtinAllFieldsProofs.StageRingChange.FaithfulCore
