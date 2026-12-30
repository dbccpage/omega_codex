import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k}

theorem der_apply_zero (hE : Der E) : E 0 = 0 := by
  have h := hE.1 0 0
  simpa using h

theorem der_apply_one (hE : Der E) : E 1 = 0 := by
  have h := hE.2 1 1
  simpa using h

theorem connection_add (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (v w : Fin t → k) :
    nb E B (v + w) = nb E B v + nb E B w := by
  funext i
  simp only [nb, Pi.add_apply, hE.1, Matrix.mulVec_add]
  ring

theorem connection_smul (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (a : k) (v : Fin t → k) :
    nb E B (a • v) = E a • v + a • nb E B v := by
  funext i
  simp only [nb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE.2, Matrix.mulVec_smul]
  ring

theorem leib_nb_of_der (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) : Leib E (nb E B) :=
  ⟨connection_add hE B, connection_smul hE B⟩

theorem connection_zero (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) : nb E B 0 = 0 := by
  have h := connection_add hE B 0 0
  simpa using h

theorem connection_sub (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (v w : Fin t → k) :
    nb E B (v - w) = nb E B v - nb E B w := by
  have h := connection_add hE B (v - w) w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem connection_sum (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) {ι : Type} (s : Finset ι)
    (f : ι → Fin t → k) : nb E B (∑ i ∈ s, f i) = ∑ i ∈ s, nb E B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using connection_zero hE B
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, connection_add hE, ih]

def vectorMap (σ : k ≃+* k) {t : ℕ} (v : Fin t → k) : Fin t → k := fun i => σ (v i)

theorem vectorMap_apply (σ : k ≃+* k) {t : ℕ} (v : Fin t → k) (i : Fin t) : vectorMap σ v i = σ (v i) := rfl
theorem vectorMap_add (σ : k ≃+* k) {t : ℕ} (v w : Fin t → k) : vectorMap σ (v + w) = vectorMap σ v + vectorMap σ w := by
  funext i; simp [vectorMap]
theorem vectorMap_sub (σ : k ≃+* k) {t : ℕ} (v w : Fin t → k) : vectorMap σ (v - w) = vectorMap σ v - vectorMap σ w := by
  funext i; simp [vectorMap]
theorem vectorMap_zero (σ : k ≃+* k) {t : ℕ} : vectorMap σ (0 : Fin t → k) = 0 := by
  funext i; simp [vectorMap]
theorem vectorMap_smul (σ : k ≃+* k) {t : ℕ} (a : k) (v : Fin t → k) : vectorMap σ (a • v) = σ a • vectorMap σ v := by
  funext i; simp [vectorMap]
theorem vectorMap_vectorMap_symm (σ : k ≃+* k) {t : ℕ} (v : Fin t → k) : vectorMap σ (vectorMap σ.symm v) = v := by
  funext i; simp [vectorMap]
theorem vectorMap_symm_vectorMap (σ : k ≃+* k) {t : ℕ} (v : Fin t → k) : vectorMap σ.symm (vectorMap σ v) = v := by
  funext i; simp [vectorMap]
theorem vectorMap_sum (σ : k ≃+* k) {t : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fin t → k) :
    vectorMap σ (∑ i ∈ s, f i) = ∑ i ∈ s, vectorMap σ (f i) := by
  funext i; simp [vectorMap, Finset.sum_apply]
theorem vectorMap_single_one (σ : k ≃+* k) {t : ℕ} (j : Fin t) : vectorMap σ (Pi.single j (1 : k)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [vectorMap]
  · simp [vectorMap, Pi.single_eq_of_ne h]

theorem map_mulVec_vectorMap (σ : k ≃+* k) {t s : ℕ} (M : Matrix (Fin s) (Fin t) k) (v : Fin t → k) :
    (M.map σ).mulVec (vectorMap σ v) = vectorMap σ (M.mulVec v) := by
  funext i
  simp [vectorMap, Matrix.mulVec, dotProduct, map_sum]

theorem matrix_map_eq_of_entries_fixed {σ : k ≃+* k} {t : ℕ} {B : Matrix (Fin t) (Fin t) k} (hB : ∀ i j, σ (B i j) = B i j) :
    B.map σ = B := by
  ext i j; simp [hB]

theorem connection_vectorMap {σ : k ≃+* k} (h : Comm E σ) {t : ℕ} {B : Matrix (Fin t) (Fin t) k}
    (hB : ∀ i j, σ (B i j) = B i j) (v : Fin t → k) : nb E B (vectorMap σ v) = vectorMap σ (nb E B v) := by
  funext i
  have h1 := congrFun (map_mulVec_vectorMap σ B v) i
  rw [matrix_map_eq_of_entries_fixed hB] at h1
  simp only [nb, h1, vectorMap_apply, map_add, h (v i)]

theorem comm_ringEquiv_symm₂ {σ : k ≃+* k} (h : Comm E σ) : Comm E σ.symm := fun a => by
  apply σ.injective
  rw [h]; simp

theorem fix_symm {σ : k ≃+* k} {a : k} (h : σ a = a) : σ.symm a = a := by
  apply σ.injective; simp [h]

section grp
variable {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)}

theorem ringAction_one_apply_of_mul (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) (a : k) : τ 1 a = a := by
  apply (τ 1).injective
  rw [← hm, one_mul]

theorem ringAction_inv_apply_apply (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) (γ : Γ) (a : k) : τ γ⁻¹ (τ γ a) = a := by
  rw [← hm, inv_mul_cancel, ringAction_one_apply_of_mul hm]

theorem tau_inv' (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) (γ : Γ) (a : k) : τ γ (τ γ⁻¹ a) = a := by
  rw [← hm, mul_inv_cancel, ringAction_one_apply_of_mul hm]

theorem vectorMap_mul (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) (γ γ' : Γ) {t : ℕ} (v : Fin t → k) :
    vectorMap (τ (γ * γ')) v = vectorMap (τ γ) (vectorMap (τ γ') v) := by
  funext i; simp [vectorMap, hm]

theorem vectorMap_one (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) {t : ℕ} (v : Fin t → k) :
    vectorMap (τ 1) v = v := by
  funext i; simp [vectorMap, ringAction_one_apply_of_mul hm]

def isGroupStableSubspace (τ : Γ → (k ≃+* k)) {t : ℕ} (W : Submodule k (Fin t → k)) : Prop :=
  ∀ γ, ∀ v ∈ W, vectorMap (τ γ) v ∈ W
end grp

section st
variable {V : Type} [AddCommGroup V] [Module k V] {Θ : V → V}

theorem st_bot (h0 : Θ 0 = 0) : IsStableSubmodule₈ Θ (⊥ : Submodule k V) := fun v hv => by
  rw [Submodule.mem_bot] at hv; subst hv; rw [h0]; exact Submodule.zero_mem _
theorem stable_top_submodule : IsStableSubmodule₈ Θ (⊤ : Submodule k V) := fun _ _ => Submodule.mem_top
theorem stable_inf_submodule {A A' : Submodule k V} (h : IsStableSubmodule₈ Θ A) (h' : IsStableSubmodule₈ Θ A') : IsStableSubmodule₈ Θ (A ⊓ A') :=
  fun v hv => ⟨h v hv.1, h' v hv.2⟩
theorem stable_sup_of_additive (ha : ∀ v w, Θ (v + w) = Θ v + Θ w) {A A' : Submodule k V} (h : IsStableSubmodule₈ Θ A) (h' : IsStableSubmodule₈ Θ A') :
    IsStableSubmodule₈ Θ (A ⊔ A') := fun v hv => by
  obtain ⟨a, ha1, b, hb1, rfl⟩ := Submodule.mem_sup.mp hv
  rw [ha]
  exact Submodule.add_mem_sup (h a ha1) (h' b hb1)
end st

end
end AbsoluteGrothendieck.HolonomyTower.Desc
