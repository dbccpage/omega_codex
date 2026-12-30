import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.ExteriorDerivation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open exteriorPower Finset

def expo {A : Type} [Ring A] [Algebra ℂ A] (a : A) (K : ℕ) : A :=
  ∑ r ∈ range K, ((r.factorial : ℂ)⁻¹) • a ^ r

theorem truncatedExp_eq_of_pow_eq_zero {A : Type} [Ring A] [Algebra ℂ A] (a : A) {k K : ℕ} (h : a ^ k = 0) (hk : k ≤ K) :
    expo a K = expo a k := by
  unfold expo
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have : ∑ r ∈ Ico k K, ((r.factorial : ℂ)⁻¹) • a ^ r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [pow_eq_zero_of_le (Finset.mem_Ico.1 hr).1 h, smul_zero]
  rw [this, add_zero]

section Exp
variable {M : Type} [AddCommGroup M] [Module ℂ M] {W : Type} [AddCommGroup W] [Module ℂ W]

local instance qmod {A : Type} [Ring A] [Algebra ℂ A] : Module ℚ A :=
  Module.compHom A (algebraMap ℚ ℂ)

theorem expo_eq_isNilpotent_exp {A : Type} [Ring A] [Algebra ℂ A] (a : A) {K : ℕ} (h : a ^ K = 0) :
    expo a K = IsNilpotent.exp a := by
  rw [IsNilpotent.exp_eq_sum h]
  unfold expo
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show ((r.factorial : ℚ)⁻¹ • a ^ r) = (algebraMap ℚ ℂ (r.factorial : ℚ)⁻¹) • a ^ r from rfl]
  simp

variable (n : ℕ)

def Pop (i : Fin n) (A : M →ₗ[ℂ] M) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W) where
  toFun f := f.compLinearMap (slot n i A)
  map_add' f g := by ext X; simp
  map_smul' c f := by ext X; simp

theorem Pop_apply (i : Fin n) (A : M →ₗ[ℂ] M) (f : MultilinearMap ℂ (fun _ : Fin n => M) W)
    (X : Fin n → M) : Pop n i A f X = f (Function.update X i (A (X i))) := by
  change f (fun j => slot n i A j (X j)) = _
  rw [slot_apply_eq]

theorem Pop_mul (i : Fin n) (A A' : M →ₗ[ℂ] M) :
    (Pop n i A * Pop n i A' : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = Pop n i (A' * A) := by
  ext f X
  simp only [Module.End.mul_apply, Pop_apply, Function.update_idem, Function.update_self]

theorem Pop_one (i : Fin n) :
    (Pop n i (1 : M →ₗ[ℂ] M) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = 1 := by
  ext f X
  simp only [Pop_apply, Module.End.one_apply, Function.update_eq_self]

theorem Pop_pow (i : Fin n) (A : M →ₗ[ℂ] M) (r : ℕ) :
    (Pop n i A ^ r : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = Pop n i (A ^ r) := by
  induction r with
  | zero => simp [Pop_one]
  | succ r ih => rw [pow_succ, ih, Pop_mul, ← pow_succ']

theorem Pop_zero (i : Fin n) :
    (Pop n i (0 : M →ₗ[ℂ] M) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = 0 := by
  ext f X
  simp only [Pop_apply, LinearMap.zero_apply]
  exact f.map_coord_zero i (by simp)

theorem Pop_add (i : Fin n) (A A' : M →ₗ[ℂ] M) :
    (Pop n i (A + A') : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = Pop n i A + Pop n i A' := by
  ext f X
  simp only [Pop_apply, LinearMap.add_apply, add_apply, MultilinearMap.map_update_add]

theorem Pop_smul (i : Fin n) (c : ℂ) (A : M →ₗ[ℂ] M) :
    (Pop n i (c • A) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = c • Pop n i A := by
  ext f X
  simp only [Pop_apply, LinearMap.smul_apply, smul_apply, MultilinearMap.map_update_smul]

theorem Pop_sum (i : Fin n) (s : Finset ℕ) (g : ℕ → M →ₗ[ℂ] M) :
    (Pop n i (∑ r ∈ s, g r) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) =
      ∑ r ∈ s, Pop n i (g r) := by
  induction s using Finset.induction with
  | empty => simp [Pop_zero]
  | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, Pop_add, ih]

theorem Pop_comm (i j : Fin n) (hij : i ≠ j) (A A' : M →ₗ[ℂ] M) :
    Commute (Pop n i A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) (Pop n j A') := by
  ext f X
  simp only [Module.End.mul_apply, Pop_apply]
  rw [Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_comm hij]

theorem Pop_expo_eq_expo_Pop (i : Fin n) (A : M →ₗ[ℂ] M) (K : ℕ) :
    (Pop n i (expo A K) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = expo (Pop n i A) K := by
  unfold expo
  rw [Pop_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pop_smul, Pop_pow]

def Qop (T : Finset (Fin n)) (A : M →ₗ[ℂ] M) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W) where
  toFun f := f.compLinearMap (fun j => if j ∈ T then A else LinearMap.id)
  map_add' f g := by ext X; simp
  map_smul' c f := by ext X; simp

theorem Qop_apply (T : Finset (Fin n)) (A : M →ₗ[ℂ] M) (f : MultilinearMap ℂ (fun _ : Fin n => M) W)
    (X : Fin n → M) : Qop n T A f X = f (fun j => if j ∈ T then A (X j) else X j) := by
  change f _ = f _
  congr 1
  funext j
  by_cases hj : j ∈ T <;> simp [hj]

theorem Qop_empty (A : M →ₗ[ℂ] M) :
    (Qop n ∅ A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) = 1 := by
  ext f X
  simp [Qop_apply]

theorem Qop_insert (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) (A : M →ₗ[ℂ] M) :
    (Qop n (insert i T) A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) =
      Pop n i A * Qop n T A := by
  ext f X
  simp only [Module.End.mul_apply, Pop_apply, Qop_apply]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [Finset.mem_insert, hj]

theorem Qop_expo_eq_exp_sum_Pop (A : M →ₗ[ℂ] M) (K : ℕ) (hK : A ^ K = 0) (T : Finset (Fin n)) :
    (Qop n T (expo A K) : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) =
      IsNilpotent.exp (∑ i ∈ T, Pop n i A) := by
  have hnil : ∀ i, IsNilpotent (Pop n i A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) :=
    fun i => ⟨K, by rw [Pop_pow, hK, Pop_zero]⟩
  induction T using Finset.induction with
  | empty => rw [Qop_empty, Finset.sum_empty, IsNilpotent.exp_zero]
  | insert i T hi ih =>
    rw [Qop_insert n T i hi, ih, Finset.sum_insert hi, IsNilpotent.exp_add_of_commute]
    · rw [Pop_expo_eq_expo_Pop, expo_eq_isNilpotent_exp _ (by rw [Pop_pow, hK, Pop_zero])]
    · exact Commute.sum_right _ _ _ fun k hk => Pop_comm n i k (fun h => hi (h ▸ hk)) A A
    · exact hnil i
    · exact Commute.isNilpotent_sum (fun k _ => hnil k) (fun a b _ _ => by
        by_cases hab : a = b
        · subst hab; exact Commute.refl _
        · exact Pop_comm n a b hab A A)

theorem sumPop_pow (ι : MultilinearMap ℂ (fun _ : Fin n => M) W) (D : W →ₗ[ℂ] W) (A : M →ₗ[ℂ] M)
    (hD : ∀ X, D (ι X) = ∑ i, ι (Function.update X i (A (X i)))) (r : ℕ) :
    ((∑ i, Pop n i A) ^ r : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) ι =
      (D ^ r).compMultilinearMap ι := by
  induction r with
  | zero => ext X; simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext X
    simp only [LinearMap.sum_apply, _root_.sum_apply, Pop_apply, LinearMap.compMultilinearMap_apply,
      pow_succ, Module.End.mul_apply, hD, map_sum]

theorem exists_multilinear_expo_eq_expo (ι : MultilinearMap ℂ (fun _ : Fin n => M) W) (D : W →ₗ[ℂ] W) (A : M →ₗ[ℂ] M)
    (K : ℕ) (hK : A ^ K = 0) (hD : ∀ X, D (ι X) = ∑ i, ι (Function.update X i (A (X i)))) :
    ∃ R, (∀ X, (D ^ R) (ι X) = 0) ∧ ∀ X, ι (fun i => expo A K (X i)) = expo D R (ι X) := by
  have hnil : ∀ i, IsNilpotent (Pop n i A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) :=
    fun i => ⟨K, by rw [Pop_pow, hK, Pop_zero]⟩
  obtain ⟨R, hR⟩ : IsNilpotent (∑ i, Pop n i A : Module.End ℂ (MultilinearMap ℂ (fun _ : Fin n => M) W)) :=
    Commute.isNilpotent_sum (fun k _ => hnil k) (fun a b _ _ => by
        by_cases hab : a = b
        · subst hab; exact Commute.refl _
        · exact Pop_comm n a b hab A A)
  refine ⟨R, fun X => ?_, fun X => ?_⟩
  · have h := sumPop_pow n ι D A hD R
    rw [hR] at h
    have := congrArg (fun f => f X) h
    simpa using this.symm
  · have h1 : ι (fun i => expo A K (X i)) = Qop n Finset.univ (expo A K) ι X := by
      rw [Qop_apply]; simp
    rw [h1, Qop_expo_eq_exp_sum_Pop n A K hK, ← expo_eq_isNilpotent_exp _ hR]
    unfold expo
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, _root_.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sumPop_pow n ι D A hD r, LinearMap.compMultilinearMap_apply]

theorem exteriorPower_map_truncatedExp (A : M →ₗ[ℂ] M) (K : ℕ) (hK : A ^ K = 0) :
    ∃ R, der n A ^ R = 0 ∧ exteriorPower.map n (expo A K) = expo (der n A) R := by
  obtain ⟨R, h1, h2⟩ := exists_multilinear_expo_eq_expo n (ιMulti ℂ n).toMultilinearMap (der n A) A K hK
    (fun X => by rw [AlternatingMap.coe_multilinearMap, der_ιMulti])
  refine ⟨R, ?_, ?_⟩
  · apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun X => ?_
    simpa using h1 X
  · apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun X => ?_
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti]
    exact h2 X

end Exp
end ArtinGaloisProofs.ExteriorPowerWeights
