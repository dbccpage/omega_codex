import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.FixedPart
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.InvariantSubspace
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section cx
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {L : Type} [Field L]
  (f : AbstractLevelHeckeAlgebra D c n →+* L)

theorem chain_map (t : AbstractLevelHeckeAlgebra D c n) (i : ℕ) :
    (C.d n i).map (chS f) * (C.opT n t i).map (chS f) = (C.opT n t (i + 1)).map (chS f) * (C.d n i).map (chS f) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain n t i]

theorem map_differential_mul_map_differential (i : ℕ) : (C.d n (i + 1)).map (chS f) * (C.d n i).map (chS f) = 0 := by
  rw [← Matrix.map_mul, C.dd n i, Matrix.map_zero _ (map_zero _)]

theorem mem_baseChangedCycles {i : ℕ} {x : Fin (C.rk n i) → L} : x ∈ baseChangedCycles C n (chS f) i ↔ (C.d n i).map (chS f) *ᵥ x = 0 := by
  simp [baseChangedCycles]

theorem baseChangedBoundaries_le_cycles (i : ℕ) : baseChangedBoundaries C n (chS f) i ≤ baseChangedCycles C n (chS f) i := by
  intro x hx
  rw [mem_baseChangedCycles]
  cases i with
  | zero => simp [baseChangedBoundaries] at hx; simp [hx]
  | succ i =>
    obtain ⟨y, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, map_differential_mul_map_differential, Matrix.zero_mulVec]

theorem cyc_inv (t : AbstractLevelHeckeAlgebra D c n) {i : ℕ} {x : Fin (C.rk n i) → L} (hx : x ∈ baseChangedCycles C n (chS f) i) :
    (C.opT n t i).map (chS f) *ᵥ x ∈ baseChangedCycles C n (chS f) i := by
  rw [mem_baseChangedCycles] at *
  rw [Matrix.mulVec_mulVec, chain_map, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem hecke_mulVec_mem_baseChangedBoundaries (t : AbstractLevelHeckeAlgebra D c n) {i : ℕ} {x : Fin (C.rk n i) → L} (hx : x ∈ baseChangedBoundaries C n (chS f) i) :
    (C.opT n t i).map (chS f) *ᵥ x ∈ baseChangedBoundaries C n (chS f) i := by
  cases i with
  | zero => simp [baseChangedBoundaries] at hx ⊢; simp [hx]
  | succ i =>
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(C.opT n t i).map (chS f) *ᵥ y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, chain_map]

theorem htpy_sub {a b : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (hab : ChainHomotopic (C.d n) a b)
    {i : ℕ} {x : Fin (C.rk n i) → L} (hx : x ∈ baseChangedCycles C n (chS f) i) :
    (a i).map (chS f) *ᵥ x - (b i).map (chS f) *ᵥ x ∈ baseChangedBoundaries C n (chS f) i := by
  obtain ⟨hh, h0, hs⟩ := hab
  rw [← Matrix.sub_mulVec, ← Matrix.map_sub _ (map_sub (chS f))]
  rw [mem_baseChangedCycles] at hx
  cases i with
  | zero =>
    rw [h0, Matrix.map_mul, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | succ i =>
    rw [hs i, Matrix.map_add _ (map_add (chS f)), Matrix.map_mul, Matrix.map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec x (((hh (i + 1)).map (chS f))), hx, Matrix.mulVec_zero, add_zero]
    exact ⟨_, rfl⟩
end cx
end ArtinGaloisProofs.cmpin
