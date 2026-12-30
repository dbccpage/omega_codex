import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.TypeCuspidality

variable {K : Type} [Field K] {m : ℕ}

def InverseFlagSubspace (h : GL (Fin m) K) (i : ℕ) : Submodule K (Fin m → K) where
  carrier := {x | ∀ a : Fin m, i ≤ a.val → (h.val *ᵥ x) a = 0}
  add_mem' := by
    intro x y hx hy a ha
    rw [mulVec_add, Pi.add_apply, hx a ha, hy a ha, add_zero]
  zero_mem' := by intro a _; simp
  smul_mem' := by
    intro c x hx a ha
    rw [mulVec_smul, Pi.smul_apply, hx a ha, smul_zero]

theorem hh (h : GL (Fin m) K) : h.val * h⁻¹.val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem hh' (h : GL (Fin m) K) : h⁻¹.val * h.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem col_eval (h : GL (Fin m) K) (a b : Fin m) :
    (h.val *ᵥ fun c => h⁻¹.val c b) a = (1 : Matrix (Fin m) (Fin m) K) a b := by
  rw [← hh h]; rfl

theorem col_mem (h : GL (Fin m) K) (i : ℕ) (b : Fin m) (hb : b.val < i) :
    (fun c => h⁻¹.val c b) ∈ InverseFlagSubspace h i := by
  intro a ha
  rw [col_eval, one_apply_ne]
  intro e; rw [e] at ha; omega

theorem finrank_inverseFlagSubspace_pos_lt (h : GL (Fin m) K) (i : ℕ) (h0 : 0 < i) (h1 : i < m) :
    0 < Module.finrank K (InverseFlagSubspace h i) ∧ Module.finrank K (InverseFlagSubspace h i) < m := by
  constructor
  · have : InverseFlagSubspace h i ≠ ⊥ := by
      intro e
      have h2 := col_mem h i ⟨0, by omega⟩ h0
      rw [e, Submodule.mem_bot] at h2
      have h3 := col_eval h ⟨0, by omega⟩ ⟨0, by omega⟩
      rw [h2, mulVec_zero, one_apply_eq] at h3
      exact zero_ne_one h3
    exact Submodule.one_le_finrank_iff.2 this
  · have : InverseFlagSubspace h i ≠ ⊤ := by
      intro e
      have h2 : (fun c => h⁻¹.val c ⟨m - 1, by omega⟩) ∈ InverseFlagSubspace h i := by rw [e]; trivial
      have h3 := h2 ⟨m - 1, by omega⟩ (by show i ≤ m - 1; omega)
      rw [col_eval, one_apply_eq] at h3
      exact one_ne_zero h3
    have h4 := Submodule.finrank_lt this
    rwa [Module.finrank_fin_fun] at h4

theorem conj_eq (h : GL (Fin m) K) (i : ℕ) (N : Matrix (Fin m) (Fin m) K)
    (hN : ∀ a b : Fin m, ¬ (a.val < i ∧ i ≤ b.val) → (h.val * N * h⁻¹.val) a b = 0) :
    (h⁻¹ * uni (fun p : Blk m i => (h.val * N * h⁻¹.val) p.1.1 p.1.2) * h).val = 1 + N := by
  have hb : blk (fun p : Blk m i => (h.val * N * h⁻¹.val) p.1.1 p.1.2) = h.val * N * h⁻¹.val := by
    ext a b
    simp only [blk, of_apply]
    split_ifs with hc
    · rfl
    · exact (hN a b hc).symm
  show h⁻¹.val * (1 + blk _) * h.val = 1 + N
  rw [hb, mul_add, add_mul, mul_one, hh']
  congr 1
  calc h⁻¹.val * (h.val * N * h⁻¹.val) * h.val = (h⁻¹.val * h.val) * N * (h⁻¹.val * h.val) := by
        simp only [Matrix.mul_assoc]
    _ = N := by rw [hh', one_mul, mul_one]

theorem rank_one (h : GL (Fin m) K) (i : ℕ) (t : K) (x y : Fin m → K) (hx : x ∈ InverseFlagSubspace h i)
    (hy : ∀ x' ∈ InverseFlagSubspace h i, y ⬝ᵥ x' = 0) :
    ∃ X : Blk m i → K, ∀ c e, (h⁻¹ * uni X * h).val c e = (1 : Matrix (Fin m) (Fin m) K) c e + t * x c * y e := by
  refine ⟨fun p : Blk m i => (h.val * vecMulVec (t • x) y * h⁻¹.val) p.1.1 p.1.2, fun c e => ?_⟩
  rw [conj_eq h i (vecMulVec (t • x) y)]
  · rw [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  · intro a b hab
    rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]
    by_cases ha : a.val < i
    · have hb : b.val < i := by
        by_contra hb; exact hab ⟨ha, by omega⟩
      have : (y ᵥ* h⁻¹.val) b = 0 := hy _ (col_mem h i b hb)
      rw [this, mul_zero]
    · have := (InverseFlagSubspace h i).smul_mem t hx a (by omega)
      rw [this, zero_mul]

end GeneralLinearForms.Proofs₂.TypeCuspidality
