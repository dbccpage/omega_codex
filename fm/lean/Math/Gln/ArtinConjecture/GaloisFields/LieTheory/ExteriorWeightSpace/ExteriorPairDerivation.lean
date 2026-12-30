import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.NilpotentExponential
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open exteriorPower Finset

section Gen
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem der_eig (n : ℕ) (A : M →ₗ[ℂ] M) (v : Fin n → M) (s : Fin n → ℂ) (h : ∀ i, A (v i) = s i • v i) :
    der n A (ιMulti ℂ n v) = (∑ i, s i) • ιMulti ℂ n v := by
  rw [der_ιMulti, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, AlternatingMap.map_update_smul, Function.update_eq_self]

theorem der_raise (n : ℕ) (A : M →ₗ[ℂ] M) (v : Fin n → M)
    (h : ∀ i, A (v i) = 0 ∨ ∃ i', i' ≠ i ∧ ∃ c : ℂ, A (v i) = c • v i') :
    der n A (ιMulti ℂ n v) = 0 := by
  rw [der_ιMulti]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with h0 | ⟨i', hne, c, hc⟩
  · rw [h0]; exact AlternatingMap.map_coord_zero _ i (by simp)
  · rw [hc, AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hne.symm, smul_zero]

theorem map_eig (n : ℕ) (g : M →ₗ[ℂ] M) (v : Fin n → M) (s : Fin n → ℂ) (h : ∀ i, g (v i) = s i • v i) :
    exteriorPower.map n g (ιMulti ℂ n v) = (∏ i, s i) • ιMulti ℂ n v := by
  rw [exteriorPower.map_apply_ιMulti]
  have : (⇑g ∘ v) = fun i => s i • v i := funext fun i => h i
  rw [this, AlternatingMap.map_smul_univ]

variable (m : ℕ)

def Wop (A : M →ₗ[ℂ] M) : (⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) →ₗ[ℂ] (⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :=
  (der m A).prodMap (der (m + 1) A)

def ExteriorPairMap (g : M →ₗ[ℂ] M) : (⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) →ₗ[ℂ] (⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :=
  (exteriorPower.map m g).prodMap (exteriorPower.map (m + 1) g)

theorem Wop_apply (A : M →ₗ[ℂ] M) (x : ⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :
    Wop m A x = (der m A x.1, der (m + 1) A x.2) := rfl

theorem exteriorPairMap_apply (g : M →ₗ[ℂ] M) (x : ⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :
    ExteriorPairMap m g x = (exteriorPower.map m g x.1, exteriorPower.map (m + 1) g x.2) := rfl

theorem Wop_add (A A' : M →ₗ[ℂ] M) : Wop m (A + A') = Wop m A + Wop m A' := by
  ext x <;> simp [Wop_apply, der_add]

theorem Wop_sub (A A' : M →ₗ[ℂ] M) : Wop m (A - A') = Wop m A - Wop m A' := by
  ext x <;> simp [Wop_apply, der_sub]

theorem Wop_smul (c : ℂ) (A : M →ₗ[ℂ] M) : Wop m (c • A) = c • Wop m A := by
  ext x <;> simp [Wop_apply, der_smul]

theorem Wop_zero : Wop m (0 : M →ₗ[ℂ] M) = 0 := by
  ext x <;> simp [Wop_apply, der_zero]

theorem Wop_comm (A A' : M →ₗ[ℂ] M) :
    Wop m (A ∘ₗ A' - A' ∘ₗ A) = Wop m A ∘ₗ Wop m A' - Wop m A' ∘ₗ Wop m A := by
  ext x <;> simp [Wop_apply, der_comm]

theorem exteriorPairMap_comp (g g' : M →ₗ[ℂ] M) : ExteriorPairMap m (g ∘ₗ g') = ExteriorPairMap m g ∘ₗ ExteriorPairMap m g' := by
  ext x <;> simp [exteriorPairMap_apply, exteriorPower.map_comp]

theorem exteriorPairMap_id : ExteriorPairMap m (LinearMap.id : M →ₗ[ℂ] M) = LinearMap.id := by
  ext x <;> simp [exteriorPairMap_apply, exteriorPower.map_id]

theorem exteriorPairMap_Wop (g A A' : M →ₗ[ℂ] M) (h : g ∘ₗ A = A' ∘ₗ g) (x : ⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :
    ExteriorPairMap m g (Wop m A x) = Wop m A' (ExteriorPairMap m g x) := by
  have h1 := map_der m g A A' h
  have h2 := map_der (m + 1) g A A' h
  simp only [exteriorPairMap_apply, Wop_apply]
  rw [← LinearMap.comp_apply, h1, ← LinearMap.comp_apply (exteriorPower.map (m + 1) g), h2]
  rfl

theorem Wop_pow (A : M →ₗ[ℂ] M) (r : ℕ) (x : ⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :
    (Wop m A ^ r) x = ((der m A ^ r) x.1, (der (m + 1) A ^ r) x.2) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    rfl

theorem exteriorPairMap_expo_mem (S : Submodule ℂ (⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M)) (A : M →ₗ[ℂ] M) (K : ℕ)
    (hK : A ^ K = 0) (hS : ∀ x ∈ S, Wop m A x ∈ S) : ∀ x ∈ S, ExteriorPairMap m (expo A K) x ∈ S := by
  obtain ⟨R1, h1, e1⟩ := exteriorPower_map_truncatedExp m A K hK
  obtain ⟨R2, h2, e2⟩ := exteriorPower_map_truncatedExp (m + 1) A K hK
  intro x hx
  have hpow : ∀ r, ∀ y ∈ S, (Wop m A ^ r) y ∈ S := by
    intro r
    induction r with
    | zero => intro y hy; simpa using hy
    | succ r ih => intro y hy; rw [pow_succ', Module.End.mul_apply]; exact hS _ (ih y hy)
  have key : ExteriorPairMap m (expo A K) x = ∑ r ∈ range (max R1 R2), ((r.factorial : ℂ)⁻¹) • (Wop m A ^ r) x := by
    rw [exteriorPairMap_apply, e1, e2, truncatedExp_eq_of_pow_eq_zero _ h1 (le_max_left R1 R2) |>.symm,
      truncatedExp_eq_of_pow_eq_zero _ h2 (le_max_right R1 R2) |>.symm]
    unfold expo
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Wop_pow]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [key]
  exact S.sum_mem fun r _ => S.smul_mem _ (hpow r x hx)

end Gen
end ArtinGaloisProofs.ExteriorPowerWeights
