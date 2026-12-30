module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

open Matrix

noncomputable section

namespace Science.WeylIntegration

def diagU {n : ℕ} (z : Fin n → Circle) : unitaryGroup (Fin n) ℂ :=
  ⟨diagonal fun i => (z i : ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj, Circle.normSq_coe]⟩

def suTorus (n : ℕ) : Subgroup (Fin n → Circle) where
  carrier := {z | ∏ i, z i = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Finset.prod_mul_distrib] at *
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, Finset.prod_inv_distrib] at *
    rw [ha, inv_one]

def diagSU {n : ℕ} (z : suTorus n) : specialUnitaryGroup (Fin n) ℂ :=
  ⟨diagonal fun i => (z.1 i : ℂ), mem_specialUnitaryGroup_iff.2 ⟨(diagU z.1).2, by
    have h : ∏ i, z.1 i = 1 := z.2
    rw [det_diagonal]
    have := congrArg Circle.coeHom h
    rwa [map_prod, map_one] at this⟩⟩

end Science.WeylIntegration
