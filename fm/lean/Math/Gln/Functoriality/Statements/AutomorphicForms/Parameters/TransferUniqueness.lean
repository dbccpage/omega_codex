import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
section
open Matrix
open scoped TensorProduct DirectSum
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace TransferUniqueness₂
def linearEquivToGL {l : ℕ} (E : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ)) : GL (Fin l) ℂ where
  val := LinearMap.toMatrix' E.toLinearMap
  inv := LinearMap.toMatrix' E.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp]; simp
  inv_val := by rw [← LinearMap.toMatrix'_comp]; simp
theorem linearEquivToGL_mulVec {l : ℕ} (E : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ)) (a : Fin l → ℂ) : (linearEquivToGL E).val *ᵥ a = E a := by
  simp [linearEquivToGL, LinearMap.toMatrix'_mulVec]
def glEquiv {l : ℕ} (X : GL (Fin l) ℂ) : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ) :=
  LinearEquiv.ofLinearMap X.val.mulVecLin (X⁻¹).val.mulVecLin
    (by ext1 a; simp [← Matrix.mulVecLin_mul])
    (by ext1 a; simp [← Matrix.mulVecLin_mul])
theorem glEquiv_apply {l : ℕ} (X : GL (Fin l) ℂ) (a : Fin l → ℂ) : glEquiv X a = X.val *ᵥ a := rfl
theorem mat_ext {l : ℕ} {A B : Matrix (Fin l) (Fin l) ℂ} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun a => by simpa using h a)
theorem int_of_span {l : ℕ} {S : Set (Fin l → ℂ)} (hS : Submodule.span ℂ S = ⊤) (E : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ))
    (A B : Matrix (Fin l) (Fin l) ℂ) (h : ∀ c ∈ S, A *ᵥ E c = E (B *ᵥ c)) : A * (linearEquivToGL E).val = (linearEquivToGL E).val * B := by
  have : A.mulVecLin ∘ₗ E.toLinearMap = E.toLinearMap ∘ₗ B.mulVecLin :=
    LinearMap.ext_on hS fun c hc => by simpa using h c hc
  refine mat_ext fun a => ?_
  have h2 := LinearMap.congr_fun this a
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_coe] at h2
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, linearEquivToGL_mulVec, linearEquivToGL_mulVec, h2]
theorem exists_linearEquiv_tensor_compat {n m l : ℕ} (hl : l = n * m) (t₁ t₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ)
    (h₁ : Submodule.span ℂ {c | ∃ a b, c = t₁ a b} = ⊤) (h₂ : Submodule.span ℂ {c | ∃ a b, c = t₂ a b} = ⊤)
    (X : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (X' : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    ∃ E : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ), ∀ a b, E (t₁ a b) = t₂ (X a) (X' b) := by
  have key : ∀ t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ, Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤ →
      Function.Bijective (TensorProduct.lift t) := by
    intro t ht
    have hs : Function.Surjective (TensorProduct.lift t) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      exact ⟨a ⊗ₜ b, by simp⟩
    have hf : Module.finrank ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin m → ℂ)) = Module.finrank ℂ (Fin l → ℂ) := by
      simp [Module.finrank_tensorProduct, hl]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).2 hs, hs⟩
  let E₁ := LinearEquiv.ofBijective _ (key t₁ h₁)
  let E₂ := LinearEquiv.ofBijective _ (key t₂ h₂)
  refine ⟨E₁.symm ≪≫ₗ TensorProduct.congr X X' ≪≫ₗ E₂, fun a b => ?_⟩
  have : E₁.symm (t₁ a b) = a ⊗ₜ b := by
    rw [LinearEquiv.symm_apply_eq]; simp [E₁]
  simp [this, E₂]
section sym
variable {k : ℕ}
def stdTuple (k : ℕ) (j : Fin (k + 1)) (i : Fin k) : Fin 2 := if i.val < j.val then 0 else 1
theorem sort_ex (r : Fin k → Fin 2) : ∃ (j : Fin (k + 1)) (σ : Equiv.Perm (Fin k)), r ∘ σ = stdTuple k j := by
  classical
  let c := Fintype.card {i // r i = 0}
  have hc : c ≤ k := by simpa using Fintype.card_subtype_le (fun i => r i = 0)
  let j : Fin (k + 1) := ⟨c, by omega⟩
  have hcard : Fintype.card {i : Fin k // i.val < c} = c := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin k => i.val < c) = Finset.univ.map (Fin.castLEEmb hc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
      · rintro ⟨a, rfl⟩; exact a.2
    rw [this]; simp
  let e : {i : Fin k // i.val < c} ≃ {i // r i = 0} := Fintype.equivOfCardEq hcard
  refine ⟨j, e.extendSubtype, funext fun i => ?_⟩
  by_cases h : i.val < c
  · have := e.extendSubtype_mem i h
    simp only [Function.comp, stdTuple, j]
    rw [if_pos h]; exact this
  · have := e.extendSubtype_not_mem i h
    simp only [Function.comp, stdTuple, j]
    rw [if_neg h]
    have h2 : r (e.extendSubtype i) ≠ 0 := this
    omega
theorem expand (t : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ)) (a : Fin k → Fin 2 → ℂ) :
    t a = ∑ r : Fin k → Fin 2, (∏ i, a i (r i)) • t fun i => Pi.single (r i) 1 := by
  have ha : a = fun i => ∑ c, a i c • (Pi.single c 1 : Fin 2 → ℂ) := by
    funext i
    exact (pi_eq_sum_univ' (a i)).trans (by simp)
  conv_lhs => rw [ha]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
theorem sym_eval (t : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ))
    (s : ∀ (σ : Equiv.Perm (Fin k)) a, t (a ∘ σ) = t a) (r : Fin k → Fin 2) (j : Fin (k + 1)) (σ : Equiv.Perm (Fin k))
    (h : r ∘ σ = stdTuple k j) : (t fun i => Pi.single (r i) 1) = t fun i => Pi.single (stdTuple k j i) 1 := by
  rw [← s σ, ← h]; rfl
def symBasis (t : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ))
    (s : ∀ (σ : Equiv.Perm (Fin k)) a, t (a ∘ σ) = t a) (h : Submodule.span ℂ (Set.range t) = ⊤) :
    Module.Basis (Fin (k + 1)) ℂ (Fin (k + 1) → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun j => t fun i => Pi.single (stdTuple k j i) 1) (by
    rw [← h, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [expand t a]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    obtain ⟨j, σ, hr⟩ := sort_ex r
    rw [sym_eval t s r j σ hr]
    exact Submodule.subset_span ⟨j, rfl⟩) (by simp)
theorem symBasis_apply (t : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ)) (s) (h) (j : Fin (k + 1)) :
    symBasis t s h j = t fun i => Pi.single (stdTuple k j i) 1 := by
  simp [symBasis]
theorem sym_core0 (t₁ t₂ : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ))
    (s₁ : ∀ (σ : Equiv.Perm (Fin k)) a, t₁ (a ∘ σ) = t₁ a) (s₂ : ∀ (σ : Equiv.Perm (Fin k)) a, t₂ (a ∘ σ) = t₂ a)
    (h₁ : Submodule.span ℂ (Set.range t₁) = ⊤) (h₂ : Submodule.span ℂ (Set.range t₂) = ⊤) :
    ∃ E : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ), ∀ a, E (t₁ a) = t₂ a := by
  refine ⟨(symBasis t₁ s₁ h₁).equiv (symBasis t₂ s₂ h₂) (Equiv.refl _), fun a => ?_⟩
  rw [expand t₁ a, expand t₂ a, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨j, σ, hr⟩ := sort_ex r
  rw [map_smul, sym_eval t₁ s₁ r j σ hr, sym_eval t₂ s₂ r j σ hr, ← symBasis_apply t₁ s₁ h₁, ← symBasis_apply t₂ s₂ h₂]
  simp
theorem sym_core (t₁ t₂ : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ))
    (s₁ : ∀ (σ : Equiv.Perm (Fin k)) a, t₁ (a ∘ σ) = t₁ a) (s₂ : ∀ (σ : Equiv.Perm (Fin k)) a, t₂ (a ∘ σ) = t₂ a)
    (h₁ : Submodule.span ℂ (Set.range t₁) = ⊤) (h₂ : Submodule.span ℂ (Set.range t₂) = ⊤)
    (X : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    ∃ E : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ), ∀ a, E (t₁ a) = t₂ fun i => X (a i) := by
  let t₃ := t₂.compLinearMap fun _ => X.toLinearMap
  have e₃ : ∀ a, t₃ a = t₂ fun i => X (a i) := fun a => rfl
  have s₃ : ∀ (σ : Equiv.Perm (Fin k)) a, t₃ (a ∘ σ) = t₃ a := fun σ a => by
    rw [e₃, e₃, ← s₂ σ fun i => X (a i)]; rfl
  have h₃ : Submodule.span ℂ (Set.range t₃) = ⊤ := by
    have : Set.range t₃ = Set.range t₂ := by
      ext c
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, (e₃ a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨fun i => X.symm (a i), by rw [e₃]; simp⟩
    rw [this, h₂]
  obtain ⟨E, hE⟩ := sym_core0 t₁ t₃ s₁ s₃ h₁ h₃
  exact ⟨E, fun a => by rw [hE, e₃]⟩
end sym
section reps
variable {G H : Type*} [Monoid G] [Monoid H] {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
def tprodE {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {ρ' : Representation ℂ G V'} {σ' : Representation ℂ G W'}
    (f : ρ.Equiv σ) (g : ρ'.Equiv σ') : (ρ.tprod ρ').Equiv (σ.tprod σ') :=
  Representation.Equiv.mk (TensorProduct.congr f.toLinearEquiv g.toLinearEquiv) fun x =>
    (f.toIntertwiningMap.tensor g.toIntertwiningMap).isIntertwining' x
def representationEquivComp {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (f : ρ.Equiv σ) (h : H →* G) :
    Representation.Equiv (MonoidHom.comp ρ h) (MonoidHom.comp σ h) :=
  Representation.Equiv.mk f.toLinearEquiv fun x => f.toIntertwiningMap.isIntertwining' (h x)
def coindE (φ : G →* H) {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (f : ρ.Equiv σ) :
    (Representation.coind φ ρ).Equiv (Representation.coind φ σ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (Representation.coindMap φ f.toIntertwiningMap).toLinearMap
      (Representation.coindMap φ f.symm.toIntertwiningMap).toLinearMap
      (by ext x h; simp [Representation.coindMap_coe_apply_apply])
      (by ext x h; simp [Representation.coindMap_coe_apply_apply]))
    (Representation.coindMap φ f.toIntertwiningMap).isIntertwining'
def representationEquivDirectSum {ι : Type*} [DecidableEq ι] {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)] {ρ : ∀ i, Representation ℂ G (A i)} {σ : ∀ i, Representation ℂ G (B i)}
    (f : ∀ i, (ρ i).Equiv (σ i)) : (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (DirectSum.lmap fun i => (f i).toLinearEquiv.toLinearMap)
      (DirectSum.lmap fun i => (f i).toLinearEquiv.symm.toLinearMap)
      (by
        refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun a => ?_
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.id_apply, LinearEquiv.coe_coe]
        exact congrArg _ ((f i).toLinearEquiv.apply_symm_apply a))
      (by
        refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun a => ?_
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.id_apply, LinearEquiv.coe_coe]
        exact congrArg _ ((f i).toLinearEquiv.symm_apply_apply a)))
    (fun g => by
      refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun a => ?_
      have := LinearMap.congr_fun ((f i).toIntertwiningMap.isIntertwining' g) a
      simp only [LinearMap.comp_apply] at this
      change DirectSum.lmap (fun i => (f i).toIntertwiningMap.toLinearMap) (DirectSum.lmap (fun i => ρ i g) (DirectSum.lof ℂ ι A i a)) =
        DirectSum.lmap (fun i => σ i g) (DirectSum.lmap (fun i => (f i).toIntertwiningMap.toLinearMap) (DirectSum.lof ℂ ι A i a))
      simp only [DirectSum.lmap_lof]
      exact congrArg (DirectSum.lof ℂ ι B i) this)
end reps
end TransferUniqueness₂
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace TransferUniqueness₂
open LocalCorrespondence (LF WD Ext lf Mat)
open AutomorphicRepresentation (Fam)
variable {x y : LF} {n m l k : ℕ}
theorem conj_act {A B : Mat n} {X : GL (Fin n) ℂ} (h : A * X.val = X.val * B) (a : Fin n → ℂ) :
    A *ᵥ (X.val *ᵥ a) = X.val *ᵥ (B *ᵥ a) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
theorem weilDeligne_iso_of_isTensor {V₁ V₂ : WD x n} {V₁' V₂' : WD x m} {U₁ U₂ : WD x l} (h : V₁.Iso V₂) (h' : V₁'.Iso V₂')
    (a₁ : V₁.IsTensorProductWD V₁' U₁) (a₂ : V₂.IsTensorProductWD V₂' U₂) : U₁.Iso U₂ := by
  obtain ⟨Y, hN, hρ⟩ := h
  obtain ⟨Y', hN', hρ'⟩ := h'
  obtain ⟨hl, t₁, sp₁, r₁⟩ := a₁
  obtain ⟨-, t₂, sp₂, r₂⟩ := a₂
  obtain ⟨E, hE⟩ := exists_linearEquiv_tensor_compat hl t₁ t₂ sp₁ sp₂ (glEquiv Y) (glEquiv Y')
  refine ⟨linearEquivToGL E, int_of_span sp₁ E _ _ ?_, fun w => int_of_span sp₁ E _ _ ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [(r₁ a b).1, map_add, hE, hE, hE]
    simp only [glEquiv_apply]
    rw [(r₂ _ _).1, conj_act hN, conj_act hN']
  · rintro _ ⟨a, b, rfl⟩
    rw [(r₁ a b).2 w, hE, hE]
    simp only [glEquiv_apply]
    rw [(r₂ _ _).2 w, conj_act (hρ w), conj_act (hρ' w)]
theorem fin_sym {V₁ V₂ : WD x 2} {U₁ U₂ : WD x (k + 1)} (h : V₁.Iso V₂) (a₁ : V₁.IsSym k U₁) (a₂ : V₂.IsSym k U₂) :
    U₁.Iso U₂ := by
  obtain ⟨Y, hN, hρ⟩ := h
  obtain ⟨-, -, t₁, sp₁, r₁⟩ := a₁
  obtain ⟨-, -, t₂, sp₂, r₂⟩ := a₂
  obtain ⟨E, hE⟩ := sym_core t₁ t₂ (fun σ a => (r₁ a).1 σ) (fun σ a => (r₂ a).1 σ) sp₁ sp₂ (glEquiv Y)
  refine ⟨linearEquivToGL E, int_of_span sp₁ E _ _ ?_, fun w => int_of_span sp₁ E _ _ ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [(r₁ a).2.1, map_sum, hE, (r₂ _).2.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hE]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, glEquiv_apply]
      exact conj_act hN _
    · simp only [Function.update_of_ne hj]
  · rintro _ ⟨a, rfl⟩
    rw [(r₁ a).2.2 w, hE, hE, (r₂ _).2.2 w]
    congr 1
    funext i
    simp only [glEquiv_apply]
    exact conj_act (hρ w) _
theorem conj_three {A B C D : Mat n} {X₁ Y X₂ : GL (Fin n) ℂ} (h₁ : A * X₁.val = X₁.val * B) (h : C * Y.val = Y.val * B)
    (h₂ : D * X₂.val = X₂.val * C) : D * (X₂ * Y * X₁⁻¹).val = (X₂ * Y * X₁⁻¹).val * A := by
  have e₁ : X₁⁻¹.val * X₁.val = 1 := by rw [← Units.val_mul]; simp
  have e₂ : X₁.val * X₁⁻¹.val = 1 := by rw [← Units.val_mul]; simp
  have hi : B * X₁⁻¹.val = X₁⁻¹.val * A := by
    calc B * X₁⁻¹.val = X₁⁻¹.val * (X₁.val * B) * X₁⁻¹.val := by rw [← Matrix.mul_assoc, e₁, Matrix.one_mul]
      _ = X₁⁻¹.val * (A * X₁.val) * X₁⁻¹.val := by rw [h₁]
      _ = X₁⁻¹.val * A * (X₁.val * X₁⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = X₁⁻¹.val * A := by rw [e₂, Matrix.mul_one]
  simp only [Units.val_mul]
  calc D * (X₂.val * Y.val * X₁⁻¹.val) = (D * X₂.val) * Y.val * X₁⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = X₂.val * (C * Y.val) * X₁⁻¹.val := by rw [h₂]; simp only [Matrix.mul_assoc]
    _ = X₂.val * Y.val * (B * X₁⁻¹.val) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = X₂.val * Y.val * X₁⁻¹.val * A := by rw [hi]; simp only [Matrix.mul_assoc]
theorem fin_res (e : Ext x y) (hI : ∀ w', ∃ w, e.Im w' w) {V₁ V₂ : WD x n} {U₁ U₂ : WD y n} (h : V₁.Iso V₂)
    (a₁ : WD.IsRes e V₁ U₁) (a₂ : WD.IsRes e V₂ U₂) : U₁.Iso U₂ := by
  obtain ⟨Y, hN, hρ⟩ := h
  obtain ⟨X₁, n₁, r₁⟩ := a₁
  obtain ⟨X₂, n₂, r₂⟩ := a₂
  refine ⟨X₂ * Y * X₁⁻¹, conj_three n₁ hN n₂, fun w' => ?_⟩
  obtain ⟨w, hw⟩ := hI w'
  exact conj_three (r₁ w' w hw) (hρ w) (r₂ w' w hw)
theorem inf_sym {Γ : Subgroup (Quaternion ℝ)ˣ} {ρ₁ ρ₂ : Representation ℂ Γ (Fin 2 → ℂ)}
    {R₁ R₂ : Representation ℂ Γ (Fin (k + 1) → ℂ)} (f : Nonempty (ρ₁.Equiv ρ₂)) (a₁ : ArchimedeanLanglandsParameter.IsSym k ρ₁ R₁)
    (a₂ : ArchimedeanLanglandsParameter.IsSym k ρ₂ R₂) : Nonempty (R₁.Equiv R₂) := by
  obtain ⟨f⟩ := f
  obtain ⟨s₁, p₁, q₁, sp₁, -⟩ := a₁
  obtain ⟨s₂, p₂, q₂, sp₂, -⟩ := a₂
  obtain ⟨E, hE⟩ := sym_core s₁ s₂ p₁ p₂ sp₁ sp₂ f.toLinearEquiv
  refine ⟨Representation.Equiv.mk E fun g => LinearMap.ext_on sp₁ ?_⟩
  rintro _ ⟨a, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [q₁, hE, hE, q₂]
  congr 1
  funext i
  exact LinearMap.congr_fun (f.toIntertwiningMap.isIntertwining' g) (a i)
section places
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
theorem over_finite (v : RamanujanSelberg.Pl F) : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := by
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  have := hf.to_subtype
  refine Finite.of_injective (β := Ideal.primesOver v.asIdeal (𝓞 K))
    (fun w => ⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩⟩) ?_
  intro a b hab
  exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val hab))
theorem emb_over (τ : F →+* ℂ) (w : InfinitePlace K) (h : w.comap (algebraMap F K) = .mk τ) :
    ∃ t : K →+* ℂ, t.comp (algebraMap F K) = τ ∧ InfinitePlace.mk t = w := by
  have h0 : InfinitePlace.mk (w.embedding.comp (algebraMap F K)) = InfinitePlace.mk τ := by
    rw [← h, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.1 h0 with h1 | h1
  · exact ⟨w.embedding, h1, w.mk_embedding⟩
  · refine ⟨ComplexEmbedding.conjugate w.embedding, ?_, by rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]⟩
    rw [← h1]; rfl
end places
end TransferUniqueness₂
open LocalCorrespondence (lf)
open TransferUniqueness₂
theorem tRu : TRu := by
  intro hG hU hI F _ _
  refine ⟨?_, ?_, ?_⟩
  · intro n n' φ₁ φ₂ φ₁' φ₂' ψ₁ ψ₂ h h' a₁ a₂
    refine ⟨fun v => weilDeligne_iso_of_isTensor (h.1 v) (h'.1 v) (a₁.1 v) (a₂.1 v), fun τ => ?_⟩
    obtain ⟨f⟩ := h.2 τ
    obtain ⟨f'⟩ := h'.2 τ
    obtain ⟨g₁⟩ := a₁.2 τ
    obtain ⟨g₂⟩ := a₂.2 τ
    exact ⟨g₁.trans ((tprodE f f').trans g₂.symm)⟩
  · intro k φ₁ φ₂ ψ₁ ψ₂ h a₁ a₂
    exact ⟨fun v => fin_sym (h.1 v) (a₁.1 v) (a₂.1 v), fun τ => inf_sym (h.2 τ) (a₁.2 τ) (a₂.2 τ)⟩
  · intro K _ _ _
    refine ⟨?_, ?_⟩
    · intro n φ₁ φ₂ ψ₁ ψ₂ h a₁ a₂
      refine ⟨fun w => ?_, fun τ => ?_⟩
      · obtain ⟨e, he⟩ := ((hG F K).1 w)
        exact fin_res e (hI _ _ e) (h.1 _) (a₁.1 _ w e he) (a₂.1 _ w e he)
      · obtain ⟨f⟩ := h.2 (τ.comp (algebraMap F K))
        obtain ⟨g₁⟩ := a₁.2 τ
        obtain ⟨g₂⟩ := a₂.2 τ
        exact ⟨g₁.trans ((representationEquivComp f _).trans g₂.symm)⟩
    · intro n l φ₁ φ₂ ψ₁ ψ₂ h a₁ a₂
      refine ⟨fun v => ?_, fun τ => ?_⟩
      · have : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := over_finite v
        let _ : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := Fintype.ofFinite _
        have hx : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf w.1), e.Over := by
          rintro ⟨w, rfl⟩
          exact (hG F K).1 w
        choose e he using hx
        have i₁ : LocalCorrespondence.WD.IsInd e (fun w => φ₁.fin w.1) (ψ₁.fin v) := a₁.1 v e he
        have i₂ : LocalCorrespondence.WD.IsInd e (fun w => φ₂.fin w.1) (ψ₂.fin v) := a₂.1 v e he
        have i₃ : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, (φ₁.fin w.1).Iso (φ₂.fin w.1) := fun w => h.1 w.1
        exact hU (lf v) {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} (fun w => lf w.1) e n l (fun w => φ₁.fin w.1) (fun w => φ₂.fin w.1)
          (ψ₁.fin v) (ψ₂.fin v) i₃ i₁ i₂
      · have hx := fun w : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} => emb_over τ w.1 w.2
        choose t ht hm using hx
        obtain ⟨g₁⟩ := a₁.2 τ t ht hm
        obtain ⟨g₂⟩ := a₂.2 τ t ht hm
        have f := fun w => (h.2 (t w)).some
        exact ⟨g₁.trans ((representationEquivDirectSum fun w => coindE _ (f w)).trans g₂.symm)⟩
end AutomorphicRepComparison
end
end
