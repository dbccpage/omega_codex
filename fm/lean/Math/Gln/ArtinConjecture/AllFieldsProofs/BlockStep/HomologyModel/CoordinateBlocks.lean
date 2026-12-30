import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange

variable {R : Type} [CommRing R]

def idx (D : Finset ℤ) (m : ℤ → ℕ) : Finset (ℤ × ℕ) := D.biUnion fun j => (Finset.range (m j)).image fun q => (j, q)

theorem mem_idx {D : Finset ℤ} {m : ℤ → ℕ} {j : ℤ} {q : ℕ} : (j, q) ∈ idx D m ↔ j ∈ D ∧ q < m j := by
  simp [idx]

variable (D : Finset ℤ) (m : ℤ → ℕ)

abbrev hh : ℕ := (idx D m).card
def eqv : idx D m ≃ Fin (hh D m) := (idx D m).equivFin
def dg (u : Fin (hh D m)) : ℤ := ((eqv D m).symm u).1.1

def inc (j : ℤ) : (Fin (m j) → R) →ₗ[R] (Fin (hh D m) → R) where
  toFun w u := if ((eqv D m).symm u).1.1 = j then (if hq : ((eqv D m).symm u).1.2 < m j then w ⟨_, hq⟩ else 0) else 0
  map_add' w w' := by ext u; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c w := by ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

def res (j : ℤ) : (Fin (hh D m) → R) →ₗ[R] (Fin (m j) → R) where
  toFun v q := if hj : j ∈ D then v (eqv D m ⟨(j, q.1), mem_idx.2 ⟨hj, q.2⟩⟩) else 0
  map_add' v v' := by ext q; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem res_inc {j : ℤ} (hj : j ∈ D) : res (R := R) D m j ∘ₗ inc D m j = LinearMap.id := by
  ext w q
  simp [res, inc, hj, eqv]

theorem inc_res (j : ℤ) : inc (R := R) D m j ∘ₗ res D m j = blk (dg D m) j := by
  ext v u
  simp only [LinearMap.comp_apply, blk, Matrix.toLin'_apply, Matrix.mulVec_diagonal, dg]
  obtain ⟨⟨⟨j', q⟩, hm⟩, rfl⟩ := (eqv D m).surjective u
  rw [mem_idx] at hm
  by_cases e : j' = j
  · subst e
    simp [inc, res, hm.1, hm.2]
  · simp [inc, e]

theorem blk_inc (j : ℤ) : blk (dg D m) j ∘ₗ inc (R := R) D m j = inc D m j := by
  ext w u
  simp only [LinearMap.comp_apply, blk, Matrix.toLin'_apply, Matrix.mulVec_diagonal, dg]
  by_cases e : ((eqv D m).symm u).1.1 = j
  · simp [e]
  · simp [e, inc]

theorem res_blk (j : ℤ) : res (R := R) D m j ∘ₗ blk (dg D m) j = res D m j := by
  ext v q
  by_cases hj : j ∈ D
  · simp [res, hj, blk, Matrix.mulVec_diagonal, dg]
  · simp [res, hj]

theorem blk_out {j : ℤ} (hj : j ∉ D) : blk (A := R) (dg D m) j = 0 := by
  refine LinearMap.ext fun v => funext fun u => ?_
  simp only [blk, Matrix.toLin'_apply, Matrix.mulVec_diagonal, LinearMap.zero_apply, Pi.zero_apply, dg]
  obtain ⟨⟨⟨j', q⟩, hm⟩, rfl⟩ := (eqv D m).surjective u
  rw [mem_idx] at hm
  have : j' ≠ j := fun e => hj (e ▸ hm.1)
  simp [this]

end ArtinAllFieldsProofs.StageRingChange
