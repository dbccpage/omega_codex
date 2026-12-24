import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-! The matrix-unit proof of the conditional multiplicity of the Pauli module. -/

namespace TFQM.PauliModuleClassification

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (ρ : Matrix (Fin 2) (Fin 2) K →ₐ[K] Module.End K V)

/-- The action of the named matrix units. -/
def unitAction (i j : Fin 2) : Module.End K V := ρ (Matrix.single i j 1)

private theorem unitAction_same (i j k : Fin 2) (v : V) :
    unitAction ρ i j (unitAction ρ j k v) = unitAction ρ i k v := by
  simp [unitAction, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_same]

private theorem unitAction_ne (i j k l : Fin 2) (h : j ≠ k) (v : V) :
    unitAction ρ i j (unitAction ρ k l v) = 0 := by
  simp [unitAction, ← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ h]

private theorem unitAction_diagonal (v : V) : unitAction ρ 0 0 v + unitAction ρ 1 1 v = v := by
  have h : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K) + Matrix.single 1 1 1 = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have h' : unitAction ρ 0 0 + unitAction ρ 1 1 = 1 := by
    simpa only [unitAction, map_add, map_one] using congrArg ρ h
  exact congrArg (fun f : Module.End K V => f v) h'

/-- The multiplicity space of a matrix-algebra representation. -/
abbrev Corner := LinearMap.range (unitAction ρ 0 0)

private theorem fixed_on_corner (w : Corner ρ) : unitAction ρ 0 0 (w : V) = w := by
  obtain ⟨v, hv⟩ := w.property
  rw [← hv, unitAction_same]

/-- Coordinates given by the two matrix units in the first row.
The inverse uses the two units in the first column. -/
def split : V ≃ₗ[K] Corner ρ × Corner ρ where
  toFun v := ⟨⟨unitAction ρ 0 0 v, LinearMap.mem_range_self _ _⟩,
    ⟨unitAction ρ 0 1 v, ⟨unitAction ρ 0 1 v, unitAction_same ρ 0 0 1 v⟩⟩⟩
  invFun w := w.1 + unitAction ρ 1 0 w.2
  left_inv v := by
    change unitAction ρ 0 0 v + unitAction ρ 1 0 (unitAction ρ 0 1 v) = v
    rw [unitAction_same, unitAction_diagonal]
  right_inv w := by
    apply Prod.ext <;> apply Subtype.ext
    · change unitAction ρ 0 0 (w.1 + unitAction ρ 1 0 w.2) = w.1
      rw [map_add, unitAction_ne ρ 0 0 1 0 (by decide), add_zero, fixed_on_corner]
    · change unitAction ρ 0 1 (w.1 + unitAction ρ 1 0 w.2) = w.2
      rw [map_add, unitAction_same, fixed_on_corner]
      have h : unitAction ρ 0 1 (w.1 : V) = 0 := by
        obtain ⟨v, hv⟩ := w.1.property
        rw [← hv, unitAction_ne ρ 0 1 0 0 (by decide)]
      rw [h, zero_add]
  map_add' v w := by
    apply Prod.ext <;> apply Subtype.ext <;> exact map_add _ v w
  map_smul' r v := by
    apply Prod.ext <;> apply Subtype.ext <;> exact map_smul _ r v

private theorem first_row_action (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (v : V) :
    unitAction ρ 0 i (ρ A v) =
      A i 0 • unitAction ρ 0 0 v + A i 1 • unitAction ρ 0 1 v := by
  have h : Matrix.single (0 : Fin 2) i 1 * A =
      A i 0 • Matrix.single 0 0 1 + A i 1 • Matrix.single 0 1 1 := by
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.single, Matrix.mul_apply]
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => ρ M v) h
  simpa only [unitAction, map_mul, map_add, map_smul, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply] using h'

/-- In the two corner coordinates the representation acts by the usual
two-by-two scalar matrix, on every component of the corner. -/
theorem split_action (A : Matrix (Fin 2) (Fin 2) K) (v : V) :
    split ρ (ρ A v) =
      (A 0 0 • (split ρ v).1 + A 0 1 • (split ρ v).2,
       A 1 0 • (split ρ v).1 + A 1 1 • (split ρ v).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact first_row_action ρ A 0 v
  · exact first_row_action ρ A 1 v

/-- An endomorphism commuting with the matrix action restricts to the corner. -/
def cornerEnd (f : Module.End K V) (h : ∀ i j, Commute f (unitAction ρ i j)) :
    Module.End K (Corner ρ) where
  toFun w := ⟨f w, by
    obtain ⟨v, hv⟩ := w.property
    refine ⟨f v, ?_⟩
    rw [← hv]
    exact congrArg (fun e : Module.End K V => e v) (h 0 0).eq.symm⟩
  map_add' u v := Subtype.ext (map_add f (u : V) (v : V))
  map_smul' r v := Subtype.ext (map_smul f r (v : V))

theorem commuting_action_in_coordinates (f : Module.End K V)
    (h : ∀ i j, Commute f (unitAction ρ i j)) (v : V) :
    split ρ (f v) = (cornerEnd ρ f h (split ρ v).1, cornerEnd ρ f h (split ρ v).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e : Module.End K V => e v) (h 0 0).eq.symm
  · exact congrArg (fun e : Module.End K V => e v) (h 0 1).eq.symm

/-- If a nonzero finite-dimensional module is supplied, its corner has
positive multiplicity. -/
theorem multiplicity_pos [Module.Finite K V] [Nontrivial V] :
    0 < Module.finrank K (Corner ρ) := by
  by_contra! h
  have h₀ : Module.finrank K (Corner ρ) = 0 := Nat.eq_zero_of_le_zero h
  have hV := (split ρ).finrank_eq
  rw [Module.finrank_prod, h₀, zero_add] at hV
  exact (Nat.ne_of_gt Module.finrank_pos) hV

/-- Finite Pauli modules have two equal coordinate blocks over the scalar field. -/
noncomputable def blockCoordinates [Module.Finite K V] :
    V ≃ₗ[K] (Fin (Module.finrank K (Corner ρ)) → K) × (Fin (Module.finrank K (Corner ρ)) → K) :=
  let e := (Module.finBasis K (Corner ρ)).equivFun
  (split ρ).trans (e.prodCongr e)

end TFQM.PauliModuleClassification
